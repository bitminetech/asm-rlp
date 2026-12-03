import RlpProofs.X86_64.MeasureReverse
import RlpProofs.X86_64.MeasureEntry

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference

private theorem partValid (region : Region) (valid : region.Valid) (offset size : Nat)
    (inside : offset + size ≤ region.bytes) :
    (Region.mk (region.base + BitVec.ofNat 64 offset) size).Valid := by
  change region.base.toNat + region.bytes ≤ 2 ^ 64 at valid
  change (region.base + BitVec.ofNat 64 offset).toNat + size ≤ 2 ^ 64
  by_cases atEnd : region.base.toNat + offset = 2 ^ 64
  · have sizeZero : size = 0 := by omega
    rw [sizeZero, Nat.add_zero]
    exact Nat.le_of_lt (region.base + BitVec.ofNat 64 offset).isLt
  · have offs : offset < 2 ^ 64 := by omega
    have total : region.base.toNat + offset < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offs, Nat.mod_eq_of_lt total]
    omega

/-- The public placement and typed record/byte layouts imply every code,
record, input-byte, scratch and saved-link permission used by the reverse pass. -/
theorem measure_access_of_core
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : MeasureCoreEntry
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    (enough : scratchSize records.size ≤ scratch.bytes) :
    MeasureAccess (permits authority) place.code items data scratch itemOffset dataOffset
      records.size bytes.size (state.regs.get .rsp) := by
  obtain ⟨layout, codeValid, _, linkValid, linkInStack, separated, execute, read, write, native⟩ := entry
  obtain ⟨table, byteTable, _, sized⟩ := layout
  have codeSeparate : scratch.Disjoint place.code := separated.2 scratch (by simp [Call.mutableRegions])
    place.code (by simp)
  have itemSeparate : scratch.Disjoint items := separated.2 scratch (by simp [Call.mutableRegions])
    items (by simp [Call.inputs])
  have dataSeparate : scratch.Disjoint data := separated.2 scratch (by simp [Call.mutableRegions])
    data (by simp [Call.inputs])
  have stackSeparate : place.stack.Disjoint scratch := (List.pairwise_cons.mp separated.1).1 scratch
    (by simp [Call.mutableRegions])
  have itemPart := partValid items table.1.1.1 itemOffset (32 * records.size) table.1.2.2.2.1
  have bytePart := partValid data byteTable.1.1.1 dataOffset bytes.size (by simpa using byteTable.1.2.2.2.1)
  have linkContains (i : Nat) (small : i < 8) :
      place.callerLink.Contains (state.regs.get .rsp + BitVec.ofNat 64 i) := by
    rw [← native.linkBase]
    exact code_address linkValid (native.linkSize.symm ▸ small)
  refine ⟨codeValid, native.codeSize, codeSeparate, itemSeparate, dataSeparate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro offset length within
    apply permits_of_lanes
    intro i small
    apply execute
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have size := native.codeSize
    exact code_address codeValid (show offset + i < place.code.bytes by omega)
  · intro offset within
    apply native.canonicalFootprint
    refine ⟨place.code, by simp, ?_⟩
    have size := native.codeSize
    exact code_address codeValid (Nat.lt_of_lt_of_le within size)
  · intro i inside field fits
    apply permits_of_lanes
    intro lane small
    apply read
    apply Or.inl
    unfold Call.inputReadable
    left
    right
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc, BitVec.ofNat_add (n := 64), ← BitVec.add_assoc]
    exact code_address itemPart (show 32 * i + (field + lane) < 32 * records.size by omega)
  · intro i inside
    apply permits_of_lanes
    intro lane small
    have zero : lane = 0 := by omega
    subst lane
    simp only [BitVec.add_zero]
    apply read
    apply Or.inl
    unfold Call.inputReadable
    right
    right
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have mapped : (Region.mk (data.base + BitVec.ofNat 64 dataOffset) (1 * bytes.size)).Valid := by simpa using bytePart
    exact code_address mapped (by simpa using inside)
  · intro i inside
    apply permits_of_lanes
    intro lane small
    have scratchAddress : scratch.Contains
        (scratch.base + BitVec.ofNat 64 (8 + 8 * i) + BitVec.ofNat 64 lane) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply code_address sized.1
      unfold scratchSize at enough
      omega
    exact (write _ (Or.inr ⟨scratch, by simp [Call.mutableRegions], scratchAddress⟩)).1
  · intro i inside
    apply permits_of_lanes
    intro lane small
    have scratchAddress : scratch.Contains
        (scratch.base + BitVec.ofNat 64 (8 + 8 * i) + BitVec.ofNat 64 lane) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply code_address sized.1
      unfold scratchSize at enough
      omega
    exact (write _ (Or.inr ⟨scratch, by simp [Call.mutableRegions], scratchAddress⟩)).2
  · apply permits_of_lanes
    intro i small
    exact read _ (Or.inr (Or.inr (linkInStack _ (linkContains i small))))
  · intro i small scratchContains
    exact stackSeparate _ ⟨linkInStack _ (linkContains i small), scratchContains⟩

theorem measure_body_entry_readable
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Rlp.Baseline.Placement} {authority : Authority}
    {state : Cpu}
    (entry : MeasureCoreEntry
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    {addr : Val}
    (read : measureBodyReadable (items.base + BitVec.ofNat 64 itemOffset)
      (data.base + BitVec.ofNat 64 dataOffset) (state.regs.get .rsp) records.size bytes.size addr) :
    entryReadable (.measure items data scratch itemOffset dataOffset records bytes) place addr := by
  obtain ⟨table, bytesAt, _, _⟩ := entry.input
  have native := entry.native
  rcases read with ⟨i, before, lane, inside, rfl⟩ | ⟨i, before, rfl⟩ | caller
  · apply Or.inl
    unfold Call.inputReadable
    left
    right
    exact code_address (partValid items table.1.1.1 itemOffset _ table.1.2.2.2.1)
      (show 32 * i + lane < 32 * records.size by omega)
  · apply Or.inl
    unfold Call.inputReadable
    right
    right
    have region := partValid data bytesAt.1.1.1 dataOffset bytes.size (by simpa using bytesAt.1.2.2.2.1)
    exact code_address (by simpa using region) (by simpa using before)
  · apply Or.inr
    apply Or.inr
    obtain ⟨lane, inside, rfl⟩ := readAccess_lane caller
    rw [← native.linkBase]
    exact code_address entry.linkValid (native.linkSize.symm ▸ inside)

theorem measure_prefix_entry_readable
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Rlp.Baseline.Placement} {authority : Authority}
    {state : Cpu}
    (entry : MeasureCoreEntry
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    {addr : Val} (read : addr ∈ measurePrefixReads state) :
    entryReadable (.measure items data scratch itemOffset dataOffset records bytes) place addr := by
  obtain ⟨table, bytesAt, _, sized⟩ := entry.input
  have native := entry.native
  have args : state.regs.get .rdi = items.base ∧ state.regs.get .rsi = data.base ∧
      state.regs.get .rdx = scratch.base := by simpa [Call.argumentPointers] using native.arguments
  have itemRegion : (Region.mk items.base 24).Valid := by
    have permitted := table.1.1.1
    have low := table.1.2.1
    have capacity := table.1.2.2.2.1
    change items.base.toNat + items.bytes ≤ 2 ^ 64 at permitted
    change items.base.toNat + 24 ≤ 2 ^ 64
    omega
  have dataRegion : (Region.mk data.base 24).Valid := by
    have permitted := bytesAt.1.1.1
    have low := bytesAt.1.2.1
    have capacity := bytesAt.1.2.2.2.1
    change data.base.toNat + data.bytes ≤ 2 ^ 64 at permitted
    change data.base.toNat + 24 ≤ 2 ^ 64
    omega
  have scratchRegion : (Region.mk scratch.base 8).Valid := by
    have permitted := sized.1
    have enough := sized.2.2.1
    change scratch.base.toNat + scratch.bytes ≤ 2 ^ 64 at permitted
    change scratch.base.toNat + 8 ≤ 2 ^ 64
    omega
  have itemField (off : Nat) (bound : off + 8 ≤ 24)
      (fromField : addr ∈ (Access.mk .read (state.regs.get .rdi + BitVec.ofNat 64 off) 8).addresses) :
      (Region.mk items.base 24).Contains addr := by
    obtain ⟨lane, inside, rfl⟩ := readAccess_lane fromField
    rw [args.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address itemRegion (show off + lane < 24 by omega)
  simp only [measurePrefixReads, List.mem_append] at read
  rcases read with ((offsetRead | countRead) | dataRead) | scratchRead
  · exact .inl (.inl (.inl (itemField 8 (by decide) offsetRead)))
  · exact .inl (.inl (.inl (itemField 16 (by decide) countRead)))
  · apply Or.inl
    unfold Call.inputReadable
    right
    left
    obtain ⟨lane, inside, rfl⟩ := readAccess_lane dataRead
    rw [args.2.1, BitVec.add_assoc]
    change (Region.mk data.base 24).Contains (data.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 lane))
    rw [← BitVec.ofNat_add]
    exact code_address dataRegion (show 8 + lane < 24 by omega)
  · apply Or.inr
    apply Or.inl
    obtain ⟨lane, inside, rfl⟩ := readAccess_lane scratchRead
    rw [args.2.2]
    exact code_address scratchRegion inside

theorem prelude_fetch_bounds : measurePrefixForms.all
    (fun row => decide (row.1 + row.2.2 ≤ image.size)) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
/-- The admitted System V entry and complete fitting measure execution agree
with the portable reference under the idle scheduler, within the published
instruction budget and with no writes outside scratch. -/
theorem measure_success_core
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : MeasureCoreEntry
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    (enough : scratchSize records.size ≤ scratch.bytes)
    (fits : subtreeLength records bytes 0 < wordLimit) :
    let call := Call.measure items data scratch itemOffset dataOffset records bytes
    ∃ out trace, target.run place authority (fun _ m => m) call.instructionBound state = some (out, trace) ∧
      call.resultAt (target.memory out) (target.status out) ∧ out.rip = place.returnAddress ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
      trace.length ≤ call.instructionBound ∧
      (∀ address, ¬ scratch.Contains address → out.mem.read address = state.mem.read address) ∧
      MeasuredSuffix out.mem scratch (lengths records bytes) (measureCallCutoff records bytes scratch.bytes) ∧
      (∀ address, ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
          records.size address → out.mem.read address = state.mem.read address) ∧
      (∃ raw, raw.map Event.public = trace ∧ TraceInitialized (entryReadable call place) (fun _ => False) raw ∧
        traceShape raw = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
          itemOffset dataOffset scratch.bytes records bytes ∧
        runUntilReturn place.code.base (permits authority) sequential (measureReverseBudget records records.size + 9)
          0 0 state = some (out, raw) ∧ raw.length ≤ measureReverseBudget records records.size + 9) := by
  let call := Call.measure items data scratch itemOffset dataOffset records bytes
  let allowed := permits authority
  let work := measureReverseBudget records records.size
  have bodyReadable (address : Val) (read : measureBodyReadable
      (items.base + BitVec.ofNat 64 itemOffset) (data.base + BitVec.ofNat 64 dataOffset)
      (state.regs.get .rsp) records.size bytes.size address) : entryReadable call place address :=
    measure_body_entry_readable entry read
  have prefixReadable (address : Val) (read : address ∈ measurePrefixReads state) :
      entryReadable call place address := measure_prefix_entry_readable entry read
  have access := measure_access_of_core entry enough
  obtain ⟨table, dataTable, wf, sized⟩ := entry.input
  have native := entry.native
  have readable := entry.read
  have args : state.regs.get .rdi = items.base ∧ state.regs.get .rsi = data.base ∧
      state.regs.get .rdx = scratch.base := by
    simpa [Call.argumentPointers] using native.arguments
  have itemHeader : (Region.mk items.base 24).Valid := by
    have permitted : items.Valid := table.1.1.1
    have lower := table.1.2.1
    have total := table.1.2.2.2.1
    change items.base.toNat + items.bytes ≤ 2 ^ 64 at permitted
    change items.base.toNat + 24 ≤ 2 ^ 64
    omega
  have dataHeader : (Region.mk data.base 24).Valid := by
    have permitted : data.Valid := dataTable.1.1.1
    have lower := dataTable.1.2.1
    have total := dataTable.1.2.2.2.1
    change data.base.toNat + data.bytes ≤ 2 ^ 64 at permitted
    change data.base.toNat + 24 ≤ 2 ^ 64
    omega
  have scratchHeader : (Region.mk scratch.base 8).Valid := by
    have permitted : scratch.Valid := sized.1
    have lower := sized.2.2.1
    change scratch.base.toNat + scratch.bytes ≤ 2 ^ 64 at permitted
    change scratch.base.toNat + 8 ≤ 2 ^ 64
    omega
  have preludeFetch (row : Nat × Form × Nat) (listed : row ∈ measurePrefixForms) :
      allowed ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2.2⟩ = true :=
    access.fetch row.1 row.2.2 (decide_eq_true_eq.mp (List.all_eq_true.mp prelude_fetch_bounds row listed))
  have itemRead (offset : Nat) (within : offset + 8 ≤ 24) :
      allowed ⟨.read, state.regs.get .rdi + BitVec.ofNat 64 offset, 8⟩ = true := by
    apply permits_of_lanes
    intro lane small
    apply readable
    apply Or.inl
    unfold Call.inputReadable
    left
    left
    rw [args.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address itemHeader (show offset + lane < 24 by omega)
  have dataRead : allowed ⟨.read, state.regs.get .rsi + 8, 8⟩ = true := by
    apply permits_of_lanes
    intro lane small
    apply readable
    apply Or.inl
    unfold Call.inputReadable
    right
    left
    rw [args.2.1, BitVec.add_assoc]
    change (Region.mk data.base 24).Contains (data.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 lane))
    rw [← BitVec.ofNat_add]
    exact code_address dataHeader (show 8 + lane < 24 by omega)
  have scratchRead : allowed ⟨.read, state.regs.get .rdx, 8⟩ = true := by
    apply permits_of_lanes
    intro lane small
    apply readable
    refine Or.inr (Or.inl ?_)
    change (Region.mk scratch.base 8).Contains _
    rw [args.2.2]
    exact code_address scratchHeader small
  have neededFits : scratchSize records.size < 2 ^ 64 := by
    exact Nat.lt_of_le_of_lt enough sized.2.2.2.1
  have countWord : WordAt state.mem.read (state.regs.get .rdi) 16 records.size :=
    args.1.symm ▸ table.1.2.2.2.2.2
  have scratchWord : WordAt state.mem.read (state.regs.get .rdx) 0 scratch.bytes :=
    args.2.2.symm ▸ sized.2.2.2
  have itemWord : state.mem.readSize .q (state.regs.get .rdi + 8) = BitVec.ofNat 64 itemOffset := by
    rw [args.1]
    exact read_word_at table.1.2.2.2.2.1
  have dataWord : state.mem.readSize .q (state.regs.get .rsi + 8) = BitVec.ofNat 64 dataOffset := by
    rw [args.2.1]
    exact read_word_at dataTable.1.2.2.2.2.1
  let prologue := X86.run measurePrefix state
  obtain ⟨prefixPC, prefixMem, prefixLive, prefixSP, prefixCount, _, _⟩ :=
    measure_prefix_cpu state native.live
  have prologuePC : prologue.rip = place.code.base + 0x29d := by
    change (X86.run measurePrefix state).rip = _
    have initialPC : state.rip = place.code.base + 0x280 := native.pc
    rw [prefixPC, initialPC, BitVec.add_assoc]
    rfl
  have noCarry : prologue.flags.cf = false := by
    change (X86.run measurePrefix state).flags.cf = false
    rw [measure_prefix_words state native.live records.size scratch.bytes countWord scratchWord neededFits,
      decide_eq_false_iff_not]
    omega
  have loaded : ImageLoaded place.code.base prologue.mem := prefixMem ▸ native.loaded
  have itemBase : prologue.regs.get .r8 = items.base + BitVec.ofNat 64 itemOffset := by
    have prepared := (measure_prefix_inputs state native.live .rdx
      (by decide) (by decide) (by decide) (by decide)).1
    change (X86.run measurePrefix state).regs.get .r8 = _
    rw [prepared, itemWord, args.1, BitVec.add_comm]
  have dataBase : prologue.regs.get .rsi = data.base + BitVec.ofNat 64 dataOffset := by
    have prepared := (measure_prefix_inputs state native.live .rdx
      (by decide) (by decide) (by decide) (by decide)).2.1
    change (X86.run measurePrefix state).regs.get .rsi = _
    rw [prepared, dataWord, args.2.1]
  have scratchBase : prologue.regs.get .rdx = scratch.base := by
    have prepared := (measure_prefix_inputs state native.live .rdx
      (by decide) (by decide) (by decide) (by decide)).2.2.1
    change (X86.run measurePrefix state).regs.get .rdx = _
    rw [prepared, args.2.2]
  have count : (prologue.regs.get .r9).toNat = records.size := by
    change ((X86.run measurePrefix state).regs.get .r9).toNat = _
    rw [prefixCount]
    have countRead : measureCount state = BitVec.ofNat 64 records.size := read_word_at countWord
    rw [countRead, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt countWord.1
  let ready : Cpu := { prologue with
    regs := prologue.regs.set .rdx (prologue.regs.get .rdx + 8)
    flags := Flags.add .q (prologue.regs.get .rdx) 8 prologue.flags
    rip := place.code.base + 0x2a7 }
  have readyCount : (ready.regs.get .r9).toNat = records.size := by
    change ((prologue.regs.set .rdx _).get .r9).toNat = _
    rwa [Regs.get_set_ne _ _ _ _ (by decide)]
  have readyItems : ready.regs.get .r8 = items.base + BitVec.ofNat 64 itemOffset := by
    change (prologue.regs.set .rdx _).get .r8 = _
    rwa [Regs.get_set_ne _ _ _ _ (by decide)]
  have readyData : ready.regs.get .rsi = data.base + BitVec.ofNat 64 dataOffset := by
    change (prologue.regs.set .rdx _).get .rsi = _
    rwa [Regs.get_set_ne _ _ _ _ (by decide)]
  have readyScratch : ready.regs.get .rdx = scratch.base + 8 := by
    change (prologue.regs.set .rdx _).get .rdx = _
    rw [Regs.get_set_same, scratchBase]
  have readySP : ready.regs.get .rsp = state.regs.get .rsp := by
    change (prologue.regs.set .rdx _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact prefixSP
  have readyLink : ready.mem.readSize .q (state.regs.get .rsp) = place.returnAddress := by
    change (X86.run measurePrefix state).mem.readSize .q _ = _
    rw [prefixMem, native.link]
  have noLengths : MeasuredSuffix ready.mem scratch (lengths records bytes) records.size := by
    intro index impossible
    have inRange := Nat.lt_of_lt_of_eq index.isLt (lengths_size records bytes)
    omega
  have readyTable : ItemsAt ready.mem.read items itemOffset records := prefixMem ▸ table
  have readyDataTable : ByteListAt ready.mem.read data dataOffset bytes := prefixMem ▸ dataTable
  have readySized : Sized ready.mem.read scratch := prefixMem ▸ sized
  obtain ⟨out, loopTrace, loopRun, loopLen, codeZero, saved, rsp, finalLive, finalLengths, loopFrame, exactLoopFrame, loopInitialized, loopShape⟩ :=
    measure_reverse_success (state := ready) records.size 9 wf fits (Nat.le_refl _) access
      rfl loaded prefixLive readyCount readyItems readyData readyScratch readySP readyLink native.canonicalReturn
      readyTable readyDataTable readySized enough noLengths
  let Output : Cpu → List Event → Prop := fun candidate trace => candidate = out ∧ trace = loopTrace
  obtain ⟨afterBranch, branchTrace, tail, branchLen, branchReads, branchShape, branchRun, sameAfter, sameTail⟩ :=
    measure_start_loop (fuel := work) (tick := 7) (post := Output)
      prologuePC loaded prefixLive noCarry (access.fetch 0x29d 6 (by decide))
      (access.fetch 0x2a3 4 (by decide)) ⟨out, loopTrace, loopRun, rfl, rfl⟩
  subst afterBranch tail
  obtain ⟨final, prelude, remaining, prefixLen, prefixReaders, preludeShape, complete, sameFinal, sameRest⟩ :=
    measure_prefix_loaded place.code.base allowed state (work + 2) 0 (post := fun candidate trace =>
      candidate = out ∧ trace = branchTrace ++ loopTrace) native.pc native.loaded native.live
      preludeFetch (itemRead 8 (by decide)) (itemRead 16 (by decide)) dataRead scratchRead
      ⟨out, branchTrace ++ loopTrace, branchRun, rfl, rfl⟩
  subst final remaining
  have workBound : work + 9 ≤ call.instructionBound := by
    have iterations := Rlp.Reference.total_child_iterations wf
    change work + 9 ≤ 2048 * (1 + records.size)
    unfold work measureReverseBudget
    omega
  have capacity : work + 2 + 7 + (call.instructionBound - (work + 9)) = call.instructionBound := by
    omega
  have budgetRun := runUntilReturn_moreFuel place.code.base allowed sequential complete
    (call.instructionBound - (work + 9))
  rw [capacity] at budgetRun
  have rootFits : ¬ wordLimit ≤ (lengths records bytes)[0]?.getD 0 := by
    change ¬ wordLimit ≤ subtreeLength records bytes 0
    omega
  have refResult : rlp_measure records bytes scratch.bytes = .ok (lengths records bytes) := by
    rw [measure_sufficient records bytes scratch.bytes enough, if_neg rootFits]
  have matchesRef : call.resultAt (target.memory out) (target.status out) := by
    change (Call.measure items data scratch itemOffset dataOffset records bytes).resultAt (memory out) (status out)
    simp only [Call.resultAt, refResult]
    exact ⟨codeZero, finalLengths⟩
  have cutoff : measureCallCutoff records bytes scratch.bytes = 0 := by
    rw [measureCallCutoff, if_neg (by omega)]
    exact cutoff_zero (fun i inside => Nat.lt_of_le_of_lt (subtree_le_root wf i inside) fits)
  refine ⟨out, (prelude ++ (branchTrace ++ loopTrace)).map Event.public, ?_, matchesRef, saved, rsp,
    finalLive, ?_, ?_, ?_, ?_, ?_⟩
  · change scheduledRun place authority (fun _ m => m) call.instructionBound state = _
    rw [scheduledRun_idle, budgetRun]
    rfl
  · rw [List.length_map, List.length_append, List.length_append, prefixLen, branchLen]
    change 7 + (2 + loopTrace.length) ≤ call.instructionBound
    change loopTrace.length ≤ work at loopLen
    omega
  · intro address outside
    exact (loopFrame address outside).trans (congrArg (fun mem : Mem => mem.read address) prefixMem)
  · rw [cutoff]
    exact fun index _ => finalLengths.2.2 index
  · intro address outside
    rw [cutoff] at outside
    exact (exactLoopFrame address outside).trans (congrArg (fun mem : Mem => mem.read address) prefixMem)
  · refine ⟨prelude ++ (branchTrace ++ loopTrace), rfl, ?_, ?_, ?_, ?_⟩
    · have initialized := loopInitialized.mono_initial bodyReadable
      have startsEmpty := initialized.mono (after := fun _ => False) (by
        rintro _ ⟨i, lower, upper, _⟩
        omega)
      refine (startsEmpty.prepend_empty branchReads).prepend_ready ?_
      exact fun addr used => .inl (prefixReadable addr (prefixReaders addr used))
    · rw [traceShape_append, traceShape_append, preludeShape, branchShape, loopShape,
        args.1, args.2.1, args.2.2, measureCallShape, if_neg (Nat.not_lt_of_ge enough), List.append_assoc]
      rfl
    · exact complete
    · rw [List.length_append, List.length_append, prefixLen, branchLen]
      change loopTrace.length ≤ work at loopLen
      change 7 + (2 + loopTrace.length) ≤ work + 9
      omega

theorem measure_access_of_entry
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    (enough : scratchSize records.size ≤ scratch.bytes) :
    MeasureAccess (permits authority) place.code items data scratch itemOffset dataOffset
      records.size bytes.size (state.regs.get .rsp) :=
  measure_access_of_core (MeasureCoreEntry.of_entry entry) enough

theorem measure_success_entry
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    (enough : scratchSize records.size ≤ scratch.bytes)
    (fits : subtreeLength records bytes 0 < wordLimit) :
    let call := Call.measure items data scratch itemOffset dataOffset records bytes
    ∃ out trace, target.run place authority (fun _ m => m) call.instructionBound state = some (out, trace) ∧
      call.resultAt (target.memory out) (target.status out) ∧ out.rip = place.returnAddress ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
      trace.length ≤ call.instructionBound ∧
      (∀ address, ¬ scratch.Contains address → out.mem.read address = state.mem.read address) ∧
      MeasuredSuffix out.mem scratch (lengths records bytes) (measureCallCutoff records bytes scratch.bytes) ∧
      (∀ address, ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
          records.size address → out.mem.read address = state.mem.read address) ∧
      (∃ raw, raw.map Event.public = trace ∧ TraceInitialized (entryReadable call place) (fun _ => False) raw ∧
        traceShape raw = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
          itemOffset dataOffset scratch.bytes records bytes) :=
  by
    obtain ⟨out, trace, run, result, rip, rsp, live, length, frame, suffix, precise, raw, observed, initialized,
        shape, _, _⟩ := measure_success_core (MeasureCoreEntry.of_entry entry) enough fits
    exact ⟨out, trace, run, result, rip, rsp, live, length, frame, suffix, precise, raw, observed, initialized, shape⟩

end Rlp.X86_64
