import RlpProofs.ARM64.MeasureEntry
import RlpProofs.ARM64.MeasurePath

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def loadItemsOffset : Arm64.Instr := .ldr .W64 .X64 false .x3 (.Offset .x0 8)
private def addItemsOffset : Arm64.Instr := .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 0
private def loadItemsCount : Arm64.Instr := .ldr .W64 .X64 false .x4 (.Offset .x0 16)
private def loadDataOffset : Arm64.Instr := .ldr .W64 .X64 false .x5 (.Offset .x1 8)
private def addDataOffset : Arm64.Instr := .addSubShift .W64 .ADD .x5 .x1 .x5 .LSL 0
private def loadScratchSize : Arm64.Instr := .ldr .W64 .X64 false .x6 (.Offset .x2 0)

def measureEntryEvents (base sp items data scratch : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base + 0x240) sp (measureByteRange (items + 8) 8),
   measureEvent (base + 0x244) sp,
   measureEvent (base + 0x248) sp (measureByteRange (items + 16) 8),
   measureEvent (base + 0x24c) sp (measureByteRange (data + 8) 8),
   measureEvent (base + 0x250) sp,
   measureEvent (base + 0x254) sp (measureByteRange scratch 8)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
/-- Six initial retirements read only the immutable ABI headers and scratch
size header. The exposed trace accounts for each of the four read words. -/
theorem measure_loads_trace {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x240) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (itemsOffset : state.mem.canRead (state.readReg64 .x0 + 8) 8 = true)
    (itemsCount : state.mem.canRead (state.readReg64 .x0 + 16) 8 = true)
    (dataOffset : state.mem.canRead (state.readReg64 .x1 + 8) 8 = true)
    (scratchSize : state.mem.canRead (state.readReg64 .x2) 8 = true)
    (itemsOffsetGrant : ∀ i, i < 8 → P (state.readReg64 .x0 + 8 + BitVec.ofNat 64 i))
    (itemsCountGrant : ∀ i, i < 8 → P (state.readReg64 .x0 + 16 + BitVec.ofNat 64 i))
    (dataOffsetGrant : ∀ i, i < 8 → P (state.readReg64 .x1 + 8 + BitVec.ofNat 64 i))
    (scratchSizeGrant : ∀ i, i < 8 → P (state.readReg64 .x2 + BitVec.ofNat 64 i)) :
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 6 ∧
      MeasureRegisters base state after ∧ after.vregs = state.vregs ∧
      (∀ event ∈ trace, event.writes = [] ∧ event.sp = state.sp) ∧
      trace = measureEntryEvents base state.sp (state.readReg64 .x0) (state.readReg64 .x1)
        (state.readReg64 .x2) := by
  let one := readWordResult state 3 0 8
  let two := addWordResult one 3 0 3
  let three := readWordResult two 4 0 16
  let four := readWordResult three 5 1 8
  let five := addWordResult four 5 1 5
  let six := readWordResult five 6 2 0
  have first : Arm64.Step (program base) state one :=
    readWord_step (offset := 0x240) (by decide) (by decide +kernel) pc loaded running itemsOffset
  have second : Arm64.Step (program base) one two :=
    addWord_step (offset := 0x244) (by decide) (by decide +kernel)
      (by simp [one, readWordResult, pc, BitVec.add_assoc]) loaded running
  have third : Arm64.Step (program base) two three :=
    readWord_step (offset := 0x248) (by decide) (by decide +kernel)
      (by simp [two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
      (by simpa (config := {decide := true}) [two, one, addWordResult, readWordResult] using itemsCount)
  have fourth : Arm64.Step (program base) three four :=
    readWord_step (offset := 0x24c) (by decide) (by decide +kernel)
      (by simp [three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
      (by simpa (config := {decide := true}) [three, two, one, addWordResult, readWordResult] using dataOffset)
  have fifth : Arm64.Step (program base) four five :=
    addWord_step (offset := 0x250) (by decide) (by decide +kernel)
      (by simp [four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
  have sixth : Arm64.Step (program base) five six :=
    readWord_step (offset := 0x254) (by decide) (by decide +kernel)
      (by simp [five, four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
      (by simpa (config := {decide := true}) [five, four, three, two, one, addWordResult, readWordResult]
        using scratchSize)

  have onePC : one.pc = base + BitVec.ofNat 64 0x244 := by simp [one, readWordResult, pc, BitVec.add_assoc]
  have twoPC : two.pc = base + BitVec.ofNat 64 0x248 := by
    simp [two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]
  have threePC : three.pc = base + BitVec.ofNat 64 0x24c := by
    simp [three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]
  have fourPC : four.pc = base + BitVec.ofNat 64 0x250 := by
    simp [four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]
  have fivePC : five.pc = base + BitVec.ofNat 64 0x254 := by
    simp [five, four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]
  have checked1 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x240 = some loadItemsOffset)
    pc loaded running (by exact running) first (by rfl) (fetch_protected code (by decide) pc)
    (by simpa [ProtectedAccesses, dataAccesses, loadItemsOffset, Arm64.evalAddrMode, Arm64.MemWidth.bytes] using itemsOffsetGrant)
  have checked2 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x244 = some addItemsOffset)
    onePC (by exact loaded) (by exact running) (by exact running) second (by rfl)
    (fetch_protected code (by decide) onePC) (by simp [ProtectedAccesses, dataAccesses, addItemsOffset])
  have checked3 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x248 = some loadItemsCount)
    twoPC (by exact loaded) (by exact running) (by exact running) third (by rfl)
    (fetch_protected code (by decide) twoPC)
    (by simpa (config := {decide := true}) [ProtectedAccesses, dataAccesses, loadItemsCount,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, two, one, addWordResult, readWordResult] using itemsCountGrant)
  have checked4 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x24c = some loadDataOffset)
    threePC (by exact loaded) (by exact running) (by exact running) fourth (by rfl)
    (fetch_protected code (by decide) threePC)
    (by simpa (config := {decide := true}) [ProtectedAccesses, dataAccesses, loadDataOffset,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, three, two, one, addWordResult, readWordResult] using dataOffsetGrant)
  have checked5 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x250 = some addDataOffset)
    fourPC (by exact loaded) (by exact running) (by exact running) fifth (by rfl)
    (fetch_protected code (by decide) fourPC) (by simp [ProtectedAccesses, dataAccesses, addDataOffset])
  have checked6 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x254 = some loadScratchSize)
    fivePC (by exact loaded) (by exact running) (by exact running) sixth (by rfl)
    (fetch_protected code (by decide) fivePC)
    (by simpa (config := {decide := true}) [ProtectedAccesses, dataAccesses, loadScratchSize,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, five, four, three, two, one, addWordResult, readWordResult] using scratchSizeGrant)
  have path : ProtectedPrefix P base ret state _ six :=
    .next checked1 rfl (.next checked2 rfl (.next checked3 rfl (.next checked4 rfl
      (.next checked5 rfl (.next checked6 rfl (.empty six))))))
  have executed : Arm64.Steps (program base) state six :=
    .step first (.step second (.step third (.step fourth (.step fifth (.step sixth (.refl _))))))
  refine ⟨six, _, path, rfl, ⟨executed, ?_, running, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · simp [six, five, four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]
  · simp (config := {decide := true}) [six, five, four, three, two, one, addWordResult, readWordResult]
  · simp (config := {decide := true}) [six, five, four, three, two, one, addWordResult, readWordResult]
  · simp (config := {decide := true}) [six, five, four, three, two, one, addWordResult, readWordResult]
  · simp (config := {decide := true}) [six, five, four, three, two, one, addWordResult, readWordResult]
  · simp (config := {decide := true}) [six, five, four, three, two, one, addWordResult, readWordResult]
  · simp (config := {decide := true}) [six, five, four, three, two, one, addWordResult, readWordResult, Arm64.Reg.x2]
  · intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

  · have read0 : two.readReg64 .x0 = state.readReg64 .x0 := by
      simp (config := {decide := true}) [two, one, readWordResult, addWordResult, Arm64.Reg.x0]
    have read1 : three.readReg64 .x1 = state.readReg64 .x1 := by
      simp (config := {decide := true}) [three, two, one, readWordResult, addWordResult, Arm64.Reg.x1]
    have read2 : five.readReg64 .x2 = state.readReg64 .x2 := by
      simp (config := {decide := true}) [five, four, three, two, one, readWordResult, addWordResult, Arm64.Reg.x2]
    change [measureEvent state.pc state.sp (measureByteRange (state.readReg64 .x0 + 8) 8),
      measureEvent one.pc state.sp,
      measureEvent two.pc state.sp (measureByteRange (two.readReg64 .x0 + 16) 8),
      measureEvent three.pc state.sp (measureByteRange (three.readReg64 .x1 + 8) 8),
      measureEvent four.pc state.sp,
      measureEvent five.pc state.sp (measureByteRange (five.readReg64 .x2 + 0) 8)] = _
    rw [pc, onePC, twoPC, threePC, fourPC, fivePC, read0, read1, read2]
    simp [measureEntryEvents]


open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

private theorem header_valid {r : Region} {n : Nat}
    (valid : r.Valid) (has : n ≤ r.bytes) : (Region.mk r.base n).Valid := by
  unfold Region.Valid at valid ⊢
  change r.base.toNat + n ≤ 2 ^ 64
  omega


/-- Read the ABI headers at the actual measure entry. The return link can
belong to another linked routine when invoked by an internal BL. -/
theorem measure_loads_trace_of_layout
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {state : Arm64.State}
    {P : Addr → Prop} {base ret : Addr}
    (layout : (Call.measure items data scratch itemsOffset dataOffset records bytes).valid
      (machineMemory state))
    (pc : state.pc = base + 0x240) (codeLoaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (borrowedCode : CodeProtected P base)
    (arg0 : state.readReg64 .x0 = items.base)
    (arg1 : state.readReg64 .x1 = data.base)
    (arg2 : state.readReg64 .x2 = scratch.base)
    (readable : ∀ addr,
      (Call.measure items data scratch itemsOffset dataOffset records bytes).inputReadable addr ∨
      (Call.measure items data scratch itemsOffset dataOffset records bytes).headerReadable addr →
      state.mem.canRead addr 1 = true)
    (itemsGrant : ∀ addr, items.Contains addr → P addr)
    (dataGrant : ∀ addr, data.Contains addr → P addr)
    (scratchGrant : ∀ addr, scratch.Contains addr → P addr) :
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧
      trace.length = 6 ∧ MeasureRegisters base state after ∧ after.vregs = state.vregs ∧
      after.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset ∧
      after.readReg64 .x4 = BitVec.ofNat 64 records.size ∧
      after.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset ∧
      after.readReg64 .x6 = BitVec.ofNat 64 scratch.bytes ∧
      (after.readReg64 .x4).toNat = records.size ∧ (after.readReg64 .x6).toNat = scratch.bytes ∧
      records.size < 2 ^ 59 ∧ CodeProtected P base ∧
      (∀ event ∈ trace, event.writes = [] ∧ event.sp = state.sp) ∧
      trace = measureEntryEvents base state.sp items.base data.base scratch.base := by
  obtain ⟨itemsAt, dataAt, _, scratchAt⟩ := layout
  obtain ⟨itemsSized, itemsLower, _, itemsSpan, itemsOffsetWord, itemsCount⟩ := itemsAt.1
  obtain ⟨dataSized, dataLower, _, _, dataOffsetWord, _⟩ := dataAt.1
  have itemsValid := header_valid itemsSized.1 (by omega : 24 ≤ items.bytes)
  have dataValid := header_valid dataSized.1 (by omega : 24 ≤ data.bytes)
  have scratchValid := header_valid scratchAt.1 scratchAt.2.2.1
  have readsItems (off : Nat) (fits : off + 8 ≤ 24) :
      state.mem.canRead (state.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true := by
    rw [arg0]
    exact caller_region_read _ (Region.mk items.base 24) itemsValid
      (fun addr h => readable addr (.inl (.inl (.inl h)))) off 8 fits
  have readsData : state.mem.canRead (state.readReg64 .x1 + 8) 8 = true := by
    rw [arg1]
    exact caller_region_read _ (Region.mk data.base 24) dataValid
      (fun addr h => readable addr (.inl (.inr (.inl h)))) 8 8 (by change 8 + 8 ≤ 24; decide)
  have readsScratch : state.mem.canRead (state.readReg64 .x2) 8 = true := by
    rw [arg2, ← BitVec.add_zero scratch.base]
    exact caller_region_read _ (Region.mk scratch.base 8) scratchValid
      (fun addr h => readable addr (.inr h)) 0 8 (by change 0 + 8 ≤ 8; decide)
  have grantItems (off : Nat) (fits : off + 8 ≤ 24) (lane : Nat) (hi : lane < 8) :
      P (state.readReg64 .x0 + BitVec.ofNat 64 off + BitVec.ofNat 64 lane) := by
    rw [arg0, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact itemsGrant _ (caller_region_contains_offset items itemsSized.1 _ (by omega))
  have grantData (lane : Nat) (hi : lane < 8) :
      P (state.readReg64 .x1 + 8 + BitVec.ofNat 64 lane) := by
    rw [arg1, BitVec.add_assoc]
    change P (data.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 lane))
    rw [← BitVec.ofNat_add]
    exact dataGrant _ (caller_region_contains_offset data dataSized.1 _ (by omega))
  have grantScratch (lane : Nat) (hi : lane < 8) :
      P (state.readReg64 .x2 + BitVec.ofNat 64 lane) := by
    rw [arg2]
    exact scratchGrant _ (caller_region_contains_offset scratch scratchAt.1 _
      (by have := scratchAt.2.2.1; omega))
  obtain ⟨s, first, loadPath, loadLen, loaded, vec, loads, loadEvents⟩ :=
    measure_loads_trace (ret := ret) pc codeLoaded running borrowedCode
      (readsItems 8 (by decide)) (readsItems 16 (by decide)) readsData readsScratch
      (grantItems 8 (by decide)) (grantItems 16 (by decide)) grantData grantScratch
  have count : s.readReg64 .x4 = BitVec.ofNat 64 records.size := by
    rw [loaded.count, arg0]
    exact read_word_at itemsCount
  have scratchWord : s.readReg64 .x6 = BitVec.ofNat 64 scratch.bytes := by
    rw [loaded.scratch, arg2, ← BitVec.add_zero scratch.base]
    exact read_word_at scratchAt.2.2.2
  have countFits : records.size < 2 ^ 59 := by have size : items.bytes < 2 ^ 64 := itemsSized.2.2.2.1; omega
  have countNat : (s.readReg64 .x4).toNat = records.size := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : records.size < 2 ^ 64)]
  have scratchNat : (s.readReg64 .x6).toNat = scratch.bytes := by
    rw [scratchWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show scratch.bytes < 2 ^ 64 from scratchAt.2.2.2.1)]

  have itemsPtr : s.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset := by
    rw [loaded.records, arg0]
    exact congrArg (items.base + ·) (read_word_at itemsOffsetWord)
  have dataPtr : s.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset := by
    rw [loaded.data, arg1]
    exact congrArg (data.base + ·) (read_word_at dataOffsetWord)
  exact ⟨s, first, loadPath, loadLen, loaded, vec, itemsPtr, count, dataPtr, scratchWord,
    countNat, scratchNat, countFits, borrowedCode, loads, by simpa [arg0, arg1, arg2] using loadEvents⟩

/-- Protect the six actual header retirements from the portable measure
entry and recover all pointer and count registers used by the loop. -/
theorem measure_loads_trace_of_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state) :
    let P := p.footprint (.measure items data scratch itemsOffset dataOffset records bytes)
    ∃ after trace, ProtectedPrefix P p.code.base p.returnAddress state trace after ∧
      trace.length = 6 ∧ MeasureRegisters p.code.base state after ∧ after.vregs = state.vregs ∧
      after.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset ∧
      after.readReg64 .x4 = BitVec.ofNat 64 records.size ∧
      after.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset ∧
      after.readReg64 .x6 = BitVec.ofNat 64 scratch.bytes ∧
      (after.readReg64 .x4).toNat = records.size ∧ (after.readReg64 .x6).toNat = scratch.bytes ∧
      records.size < 2 ^ 59 ∧ CodeProtected P p.code.base ∧
      (∀ event ∈ trace, event.writes = [] ∧ event.sp = state.sp) ∧
      trace = measureEntryEvents p.code.base state.sp items.base data.base scratch.base := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  let P := p.footprint call
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨codeValid, _, _, _, _, _, _, readable, _⟩ := entry.2.2.1
  have borrowedCode : CodeProtected P p.code.base := by
    intro off hi
    exact ⟨p.code, by simp [P, Rlp.Baseline.Placement.footprint],
      caller_region_contains_offset p.code codeValid off (by rw [native.codeSize]; exact hi)⟩
  exact measure_loads_trace_of_layout (ret := p.returnAddress) entry.2.1
    native.pc native.loaded native.status borrowedCode
    (native.arguments ⟨0, by change 0 < 3; decide⟩) (native.arguments ⟨1, by change 1 < 3; decide⟩)
    (native.arguments ⟨2, by change 2 < 3; decide⟩)
    (fun addr h => native.readable addr (readable addr (by rcases h with inp | head; exacts [.inl inp, .inr (.inl head)])))
    (fun addr h => ⟨items, by simp [call, Call.inputs], h⟩)
    (fun addr h => ⟨data, by simp [call, Call.inputs], h⟩)
    (fun addr h => ⟨scratch, by simp [call, Call.mutableRegions], h⟩)

end Rlp.ARM64
