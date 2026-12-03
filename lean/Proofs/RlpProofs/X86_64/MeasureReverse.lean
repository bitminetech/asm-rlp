import RlpProofs.X86_64.MeasureReadInputs
import RlpProofs.X86_64.MeasureWrites
import RlpProofs.WorkBound

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference Crypto.Baseline

/-- Actual permitted code, table, data, scratch and link accesses of the
reverse measurement pass. The caller supplies the corresponding regions. -/
structure MeasureAccess (allowed : Access → Bool) (code items data scratch : Region)
    (itemOffset dataOffset count dataSize : Nat) (stack : Val) : Prop where
  codeValid : code.Valid
  imageFits : image.size ≤ code.bytes
  codeSeparate : scratch.Disjoint code
  itemsSeparate : scratch.Disjoint items
  dataSeparate : scratch.Disjoint data
  fetch : ∀ offset length, offset + length ≤ image.size →
    allowed ⟨.fetch, code.base + BitVec.ofNat 64 offset, length⟩ = true
  canonicalCode : ∀ offset < image.size, canonical (code.base + BitVec.ofNat 64 offset) = true
  itemRead : ∀ i < count, ∀ field, field + 8 ≤ 32 →
    allowed ⟨.read, items.base + BitVec.ofNat 64 (itemOffset + 32 * i + field), 8⟩ = true
  dataRead : ∀ i < dataSize, allowed ⟨.read, data.base + BitVec.ofNat 64 (dataOffset + i), 1⟩ = true
  scratchRead : ∀ i < count, allowed ⟨.read, scratch.base + BitVec.ofNat 64 (8 + 8 * i), 8⟩ = true
  scratchWrite : ∀ i < count, allowed ⟨.write, scratch.base + BitVec.ofNat 64 (8 + 8 * i), 8⟩ = true
  linkRead : allowed ⟨.read, stack, 8⟩ = true
  linkSeparate : ∀ i < 8, ¬ scratch.Contains (stack + BitVec.ofNat 64 i)

def measureReverseBudget (records : Array Record) (cursor : Nat) : Nat :=
  26 * cursor + 8 * childIterations records cursor + 4

private theorem indexNat {v : Val} {n : Nat} (value : v.toNat = n) : v = BitVec.ofNat 64 n := by
  rw [← value, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem spanAddress (base : Val) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Starting at the actual measure loop head, retire each fitting record in
reverse preorder, store each exact reference length, then return status zero
through the saved link. The input protected memory is unchanged. -/
theorem measure_reverse_success {allowed : Access → Bool} {code items data scratch : Region}
    {itemOffset dataOffset : Nat} {records : Array Record} {bytes : ByteArray}
    {state : Cpu} {stack link : Val} (cursor tick : Nat)
    (wf : WellFormed records bytes) (fits : subtreeLength records bytes 0 < wordLimit)
    (bound : cursor ≤ records.size)
    (grants : MeasureAccess allowed code items data scratch itemOffset dataOffset records.size bytes.size stack)
    (pc : state.rip = code.base + 0x2a7) (imageLoaded : ImageLoaded code.base state.mem)
    (live : state.ms = none)
    (pos : (state.regs.get .r9).toNat = cursor)
    (itemBase : state.regs.get .r8 = items.base + BitVec.ofNat 64 itemOffset)
    (dataBase : state.regs.get .rsi = data.base + BitVec.ofNat 64 dataOffset)
    (scratchBase : state.regs.get .rdx = scratch.base + 8)
    (stackReg : state.regs.get .rsp = stack)
    (returnWord : state.mem.readSize .q stack = link) (returnPC : canonical link = true)
    (table : ItemsAt state.mem.read items itemOffset records)
    (dataLayout : ByteListAt state.mem.read data dataOffset bytes)
    (sized : Sized state.mem.read scratch) (enough : scratchSize records.size ≤ scratch.bytes)
    (suffix : MeasuredSuffix state.mem scratch (lengths records bytes) cursor) :
    ∃ out trace, runUntilReturn code.base allowed sequential (measureReverseBudget records cursor) 0 tick state =
      some (out, trace) ∧ trace.length ≤ measureReverseBudget records cursor ∧
      (out.regs.get .rax).toNat = 0 ∧ out.rip = link ∧ out.regs.get .rsp = stack + 8 ∧ out.ms = none ∧
      LengthsAt out.mem.read scratch (lengths records bytes) ∧
      (∀ address, ¬ scratch.Contains address → out.mem.read address = state.mem.read address) ∧
      (∀ address, ¬ writtenSlotRange scratch.base 0 cursor address →
        out.mem.read address = state.mem.read address) ∧
      TraceInitialized (measureBodyReadable (items.base + BitVec.ofNat 64 itemOffset)
        (data.base + BitVec.ofNat 64 dataOffset) stack records.size bytes.size)
        (writtenSlotRange scratch.base cursor records.size) trace ∧
      traceShape trace = measureReverseShape code.base (items.base + BitVec.ofNat 64 itemOffset)
        (data.base + BitVec.ofNat 64 dataOffset) (scratch.base + 8) stack records bytes cursor := by
  let inputs := measureBodyReadable (items.base + BitVec.ofNat 64 itemOffset)
    (data.base + BitVec.ofNat 64 dataOffset) stack records.size bytes.size
  let shapeAt := measureReverseShape code.base (items.base + BitVec.ofNat 64 itemOffset)
    (data.base + BitVec.ofNat 64 dataOffset) (scratch.base + 8) stack records bytes
  let Result : Nat → Nat → List Event → Cpu → List Event → Prop := fun budget first shape out trace =>
    trace.length ≤ budget ∧ (out.regs.get .rax).toNat = 0 ∧ out.rip = link ∧ out.regs.get .rsp = stack + 8 ∧
      out.ms = none ∧ LengthsAt out.mem.read scratch (lengths records bytes) ∧
      (∀ address, ¬ scratch.Contains address → out.mem.read address = state.mem.read address) ∧
      (∀ address, ¬ writtenSlotRange scratch.base 0 cursor address →
        out.mem.read address = state.mem.read address) ∧
      TraceInitialized inputs (writtenSlotRange scratch.base first records.size) trace ∧ traceShape trace = shape
  cases cursor with
  | zero =>
    have zero : state.regs.get .r9 = 0 := indexNat pos
    have finish (next : Cpu)
        (nextPC : next.rip = if state.regs.get .r9 = 0 then code.base + 0x34e else code.base + 0x2b0)
        (nextMem : next.mem = state.mem) (nextLive : next.ms = none) (nextRegs : next.regs = state.regs) :
        ∃ out tail, runUntilReturn code.base allowed sequential 2 0 (tick + 2) next = some (out, tail) ∧
          Result 2 0 (measureExitShape code.base stack 0x34e 2) out tail := by
      have exitPC : next.rip = code.base + 0x34e := by simpa only [zero, if_pos rfl] using nextPC
      have nextStack : next.regs.get .rsp = stack := by rwa [nextRegs]
      have safe : canonical (next.mem.readSize .q (next.regs.get .rsp)) = true := by
        rwa [nextStack, nextMem, returnWord]
      have fetch0 : allowed ⟨.fetch, next.rip, 2⟩ = true := by rw [exitPC]; exact grants.fetch 0x34e 2 (by decide)
      have read : allowed ⟨.read, next.regs.get .rsp, 8⟩ = true := by rw [nextStack]; exact grants.linkRead
      obtain ⟨out, tail, actual, length, rip, status, rsp, memory, running, returnReads, returnShape⟩ :=
        MeasureExit.returns .success (state := next) (tick + 2) exitPC
          (by rwa [nextMem]) nextLive safe fetch0 (grants.fetch 0x350 1 (by decide)) read
      rw [nextStack, nextMem, returnWord] at rip
      rw [nextStack] at rsp
      have outMem := memory.trans nextMem
      refine ⟨out, tail, actual, Nat.le_of_eq length, ?_, rip, rsp, running, ?_, ?_, ?_, ?_, ?_⟩
      · rw [status]; rfl
      · rw [outMem]
        exact measuredSuffix_finished sized (by simpa using enough) suffix
      · intro address _
        rw [outMem]
      · intro address _
        rw [outMem]
      · apply traceInitialized_of_reads
        rw [returnReads, nextStack]
        exact fun address read => .inl (.inr (.inr read))
      · simpa only [nextStack, MeasureExit.offset, MeasureExit.width] using returnShape
    obtain ⟨out, leading, tail, len, guardReads, guardShape, actual, result⟩ :=
      measure_loop_guard (fuel := 2) (tick := tick) pc imageLoaded live
        (grants.canonicalCode 0x34e (by decide)) (grants.fetch 0x2a7 3 (by decide))
        (grants.fetch 0x2aa 6 (by decide)) finish
    obtain ⟨limit, status, rip, rsp, running, lengthsAt, frame, exactFrame, init, retShape⟩ := result
    refine ⟨out, leading ++ tail, actual, ?_, status, rip, rsp, running, lengthsAt, frame, exactFrame, init.prepend_empty guardReads, ?_⟩
    · change (leading ++ tail).length ≤ 4
      rw [List.length_append, len]
      omega
    · rw [traceShape_append, guardShape, retShape, measureReverseShape]
  | succ index =>
    let recordShape := measureRecordShape code.base (items.base + BitVec.ofNat 64 itemOffset)
      (data.base + BitVec.ofNat 64 dataOffset) (scratch.base + 8) stack records bytes index
    let tailShape := measureStoreShape code.base (scratch.base + 8) index ++ shapeAt index
    let stepShape := recordShape ++ if wordLimit ≤ subtreeLength records bytes index then [] else tailShape
    let work := measureReverseBudget records index
    let recordCost := measureRecordBudget records index
    let limit := work + recordCost
    have indexInside : index < records.size := by omega
    have rep : state.regs.get .r9 = BitVec.ofNat 64 (index + 1) := indexNat pos
    have nonzero : state.regs.get .r9 ≠ 0 := by
      intro impossible
      rw [impossible] at pos
      change 0 = index + 1 at pos
      omega
    have indexCorrect : state.regs.get .r9 - 1 = BitVec.ofNat 64 index := by
      rw [rep, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have stepBudget : work + recordCost + 8 = measureReverseBudget records (index + 1) := by
      unfold work recordCost
      simp only [measureReverseBudget, measureRecordBudget, childIterations]
      omega
    have fitRecord : subtreeLength records bytes index < wordLimit := by
      exact Nat.lt_of_le_of_lt (subtree_le_root wf index indexInside) fits
    have itemFit := table.1.2.2.2.1
    have itemSize : items.bytes < 2 ^ 64 := table.1.1.2.2.2.1
    have spanFits : index + (recordAt records index).items < 2 ^ 64 := by
      have span := (wf.record index indexInside).2.1
      omega
    have literal (i : Nat) : items.base + BitVec.ofNat 64 itemOffset + BitVec.ofNat 64 (32 * i) =
        items.base + BitVec.ofNat 64 (itemOffset + 32 * i) := spanAddress _ _ _
    have dataPtr (i : Nat) : data.base + BitVec.ofNat 64 dataOffset + BitVec.ofNat 64 i =
        data.base + BitVec.ofNat 64 (dataOffset + i) := spanAddress _ _ _
    have scratchPtr (i : Nat) : scratch.base + (8 : Val) + BitVec.ofNat 64 (8 * i) =
        scratch.base + BitVec.ofNat 64 (8 + 8 * i) := spanAddress _ _ _
    have afterGuard (guarded : Cpu)
        (guardPC : guarded.rip = if state.regs.get .r9 = 0 then code.base + 0x34e else code.base + 0x2b0)
        (guardMem : guarded.mem = state.mem) (guardLive : guarded.ms = none)
        (guardRegs : guarded.regs = state.regs) :
        ∃ out events, runUntilReturn code.base allowed sequential (limit + 6) 0 (tick + 2) guarded =
          some (out, events) ∧ Result (limit + 6) (index + 1) (measureIndexShape code.base ++ stepShape) out events := by
      have nonemptyPC : guarded.rip = code.base + 0x2b0 := by simpa only [if_neg nonzero] using guardPC
      have afterIndex (addressed : Cpu) (recordPC : addressed.rip = code.base + 0x2bd)
          (indexMem : addressed.mem = guarded.mem) (indexLive : addressed.ms = none)
          (lower : addressed.regs.get .r9 = guarded.regs.get .r9 - 1)
          (pointer : addressed.regs.get .r10 = (guarded.regs.get .r9 - 1) * 32 + guarded.regs.get .r8)
          (keptIndex : ∀ r, r ≠ .r9 → r ≠ .r10 → addressed.regs.get r = guarded.regs.get r) :
          ∃ out events, runUntilReturn code.base allowed sequential (limit + 2) 0 ((tick + 2) + 4) addressed =
            some (out, events) ∧ Result (limit + 2) (index + 1) stepShape out events := by
        have oldMem : addressed.mem = state.mem := indexMem.trans guardMem
        have lowerIndex : addressed.regs.get .r9 = BitVec.ofNat 64 index := by rwa [guardRegs, indexCorrect] at lower
        have address : addressed.regs.get .r10 = items.base + BitVec.ofNat 64 (itemOffset + 32 * index) := by
          rw [pointer, guardRegs, indexCorrect, itemBase, BitVec.add_comm
            ((BitVec.ofNat 64 index) * 32) _, ← literal, BitVec.ofNat_mul]
          exact congrArg (fun term => items.base + BitVec.ofNat 64 itemOffset + term) (BitVec.mul_comm _ _)
        have retained (r : GPR) (nr : r ≠ .r9) (na : r ≠ .r10) :
            addressed.regs.get r = state.regs.get r := by rw [keptIndex r nr na, guardRegs]
        have recordInputs (i : Nat) (present : i < records.size) :
            RecordAt addressed.mem.read (items.base + BitVec.ofNat 64 (itemOffset + 32 * i)) 0 (recordAt records i) := by
          have old := table.2 ⟨i, present⟩
          rw [oldMem, recordAt, Array.getElem?_eq_getElem present]
          exact recordAt_rebase old
        have record : RecordAt addressed.mem.read (addressed.regs.get .r10) 0 (recordAt records index) := by
          rw [address]
          exact recordInputs index indexInside
        have physicalRead (field : Nat) (inside : field + 8 ≤ 32) :
            allowed ⟨.read, addressed.regs.get .r10 + BitVec.ofNat 64 field, 8⟩ = true := by
          rw [address, spanAddress]
          exact grants.itemRead index indexInside field inside
        have childReads (_ : (recordAt records index).kind = .list) :
            ChildTables addressed (items.base + BitVec.ofNat 64 itemOffset) (scratch.base + 8) records bytes
              (index + 1) (index + (recordAt records index).items) allowed := by
          have maxChild := (wf.record index indexInside).2.1
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro i lower upper
            have present : i < (lengths records bytes).size := by rw [lengths_size]; omega
            have measured := suffix ⟨i, present⟩ lower
            rw [scratchPtr, oldMem, subtreeLength, Array.getElem?_eq_getElem present]
            exact wordAt_rebase (field := 0) (by simpa only [Nat.add_zero] using measured)
          · intro i _ upper
            rw [literal]
            exact (recordInputs i (by omega)).2.2.2
          · intro i _ upper
            rw [scratchPtr]
            exact grants.scratchRead i (by omega)
          · intro i _ upper
            rw [literal]
            change allowed ⟨.read, items.base + BitVec.ofNat 64 (itemOffset + 32 * i) + BitVec.ofNat 64 24, 8⟩ = true
            rw [spanAddress]
            exact grants.itemRead i (by omega) 24 (by decide)
        have sample (kind : (recordAt records index).kind = .bytes) (single : (recordAt records index).length = 1) :
            addressed.mem.read (addressed.regs.get .rsi + BitVec.ofNat 64 (recordAt records index).offset) =
              bytes[(recordAt records index).offset]!.toBitVec := by
          have mapped := (wf.record index indexInside).2.2
          rw [kind] at mapped
          have byteInside : (recordAt records index).offset < bytes.size := by have := mapped.2; omega
          rw [oldMem, retained .rsi (by decide) (by decide), dataBase, dataPtr, getElem!_pos bytes (recordAt records index).offset byteInside]
          exact dataLayout.2 ⟨_, byteInside⟩
        have byteRead (kind : (recordAt records index).kind = .bytes) (single : (recordAt records index).length = 1) :
            allowed ⟨.read, addressed.regs.get .rsi + BitVec.ofNat 64 (recordAt records index).offset, 1⟩ = true := by
          have mapped := (wf.record index indexInside).2.2
          rw [kind] at mapped
          have byteInside : (recordAt records index).offset < bytes.size := by have := mapped.2; omega
          rw [retained .rsi (by decide) (by decide), dataBase, dataPtr]
          exact grants.dataRead _ byteInside
        have prior : MeasuredSuffix addressed.mem scratch (lengths records bytes) (index + 1) := by rwa [oldMem]
        have store (computed : Cpu) (storeTick : Nat) (storePC : computed.rip = code.base + 0x345)
            (computeMem : computed.mem = addressed.mem) (computeLive : computed.ms = none)
            (result : (computed.regs.get .rdi).toNat = subtreeLength records bytes index)
            (keptCompute : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .r11 →
              computed.regs.get r = addressed.regs.get r) :
            ∃ out tail, runUntilReturn code.base allowed sequential (work + 2) 0 storeTick computed =
              some (out, tail) ∧ Result (work + 2) (index + 1) tailShape out tail := by
          have sourceMem := computeMem.trans oldMem
          have sourceIndex : computed.regs.get .r9 = BitVec.ofNat 64 index := by
            rwa [keptCompute .r9 (by decide) (by decide) (by decide) (by decide)]
          have src (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdi) (l : r ≠ .r11)
              (n : r ≠ .r9) (h : r ≠ .r10) : computed.regs.get r = state.regs.get r :=
            (keptCompute r a c d l).trans (retained r n h)
          have present : index < (lengths records bytes).size := by simpa
          have sourceValue : (computed.regs.get .rdi).toNat = (lengths records bytes)[index] := by
            rwa [subtreeLength, Array.getElem?_eq_getElem present] at result
          have recur (next : Cpu) (nextPC : next.rip = code.base + 0x2a7)
              (nextLive : next.ms = none) (nextRegs : next.regs = computed.regs)
              (nextCode : ImageLoaded code.base next.mem) (nextScratch : Sized next.mem.read scratch)
              (nextSuffix : MeasuredSuffix next.mem scratch (lengths records bytes) index)
              (writes : ∀ address, ¬ scratch.Contains address → next.mem.read address = computed.mem.read address)
              (exactWrite : ∀ address,
                (∀ lane < 8, address ≠ scratch.base + BitVec.ofNat 64 (8 + 8 * index + lane)) →
                next.mem.read address = computed.mem.read address) :
              ∃ out tail, runUntilReturn code.base allowed sequential work 0 (storeTick + 2) next =
                some (out, tail) ∧ Result work index (shapeAt index) out tail := by
            have frame (address : Val) (outside : ¬ scratch.Contains address) :
                next.mem.read address = state.mem.read address := by rw [writes address outside, sourceMem]
            have itemsFrame : RegionAgrees items state.mem.read next.mem.read := by
              intro a h
              exact (frame a (fun s => grants.itemsSeparate a ⟨s, h⟩)).symm
            have bytesFrame : RegionAgrees data state.mem.read next.mem.read := by
              intro a h
              exact (frame a (fun s => grants.dataSeparate a ⟨s, h⟩)).symm
            have linkFrame : next.mem.readSize .q stack = link := by
              rw [← returnWord]
              apply Mem.readN_congr
              intro i small
              exact frame _ (grants.linkSeparate i small)
            have nextIndex : (next.regs.get .r9).toNat = index := by
              rw [nextRegs, sourceIndex, BitVec.toNat_ofNat]
              have limit := (state.regs.get .r9).isLt
              rw [pos] at limit
              exact Nat.mod_eq_of_lt (by omega)
            have nextItems : next.regs.get .r8 = items.base + BitVec.ofNat 64 itemOffset := by
              rwa [nextRegs, src .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            have nextData : next.regs.get .rsi = data.base + BitVec.ofNat 64 dataOffset := by
              rwa [nextRegs, src .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            have nextScratchBase : next.regs.get .rdx = scratch.base + 8 := by
              rwa [nextRegs, src .rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            have nextStack : next.regs.get .rsp = stack := by
              rwa [nextRegs, src .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            obtain ⟨out, trace, actual, len, status, rip, sp, running, lengthsAt, frameAgain, exactAgain, initialized, shape⟩ :=
              measure_reverse_success index (storeTick + 2) wf fits (by omega) grants nextPC nextCode nextLive
                nextIndex nextItems nextData nextScratchBase nextStack linkFrame returnPC
                (table.transport itemsFrame) (dataLayout.transport bytesFrame) nextScratch enough nextSuffix
            refine ⟨out, trace, actual, len, status, rip, sp, running, lengthsAt,
              (fun a outside => (frameAgain a outside).trans (frame a outside)), ?_, initialized, shape⟩
            intro address outside
            have later : ¬ writtenSlotRange scratch.base 0 index address := by
              rintro ⟨i, lower, upper, lane, inside, eq⟩
              exact outside ⟨i, lower, Nat.lt_succ_of_lt upper, lane, inside, eq⟩
            have thisSlot (lane : Nat) (inside : lane < 8) :
                address ≠ scratch.base + BitVec.ofNat 64 (8 + 8 * index + lane) :=
              fun eq => outside ⟨index, Nat.zero_le _, Nat.lt_succ_self _, lane, inside, eq⟩
            exact (exactAgain address later).trans ((exactWrite address thisSlot).trans
              (congrArg (fun mem : Mem => mem.read address) sourceMem))
          obtain ⟨out, lead, tail, n, noReads, writesOne, storeShape, actual, done⟩ :=
            measure_store_suffix (fuel := work) (tick := storeTick) present storePC (by rwa [sourceMem])
              grants.codeValid grants.imageFits grants.codeSeparate (by rwa [sourceMem]) (by simpa using enough)
              (by rwa [computeMem]) computeLive (grants.canonicalCode 0x2a7 (by decide))
              (by rwa [src .rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
              sourceIndex sourceValue (grants.fetch 0x345 4 (by decide)) (grants.fetch 0x349 5 (by decide))
              (grants.scratchWrite index indexInside) recur
          obtain ⟨len, status, rip, sp, running, lengthsAt, frame, exactFrame, initialized, observedShape⟩ := done
          have joined : TraceInitialized inputs (writtenSlotRange scratch.base (index + 1) records.size)
              (lead ++ tail) := by
            apply TraceInitialized.prepend
            · rw [noReads]
              simp
            · apply initialized.mono
              intro address written
              obtain ⟨i, lower, upper, lane, inside, addr⟩ := written
              by_cases same : i = index
              · subst i
                apply Or.inr
                rw [writesOne]
                exact List.mem_map.mpr ⟨lane, List.mem_range.mpr inside,
                  by rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
              · exact .inl ⟨i, by omega, upper, lane, inside, addr⟩
          refine ⟨out, lead ++ tail, actual, ?_, status, rip, sp, running, lengthsAt, frame, exactFrame, joined, by rw [traceShape_append, storeShape, observedShape]⟩
          rw [List.length_append, n]
          omega
        have startIndex : (addressed.regs.get .r9).toNat = index := by
          rw [lowerIndex, BitVec.toNat_ofNat]
          have enough := (state.regs.get .r9).isLt
          rw [pos] at enough
          exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨out, lead, tail, n, recordReads, recordObserved, actual, done⟩ :=
          measure_record_fitting (fuel := work + 2) (tick := (tick + 2) + 4) wf indexInside recordPC
            (by rwa [oldMem]) indexLive startIndex
            (by rwa [retained .r8 (by decide) (by decide)]) (by rwa [retained .rdx (by decide) (by decide)])
            record spanFits fitRecord sample childReads grants.fetch grants.canonicalCode
            (by simpa only [BitVec.add_zero] using physicalRead 0 (by decide))
            (physicalRead 8 (by decide)) (physicalRead 16 (by decide)) (physicalRead 24 (by decide)) byteRead store
        have fuelOrder : work + 2 + recordCost = limit + 2 := by unfold limit; omega
        rw [fuelOrder] at actual
        obtain ⟨len, status, rip, sp, running, lengthsAt, frame, exactFrame, initialized, observedShape⟩ := done
        have readOk : ∀ address ∈ traceReads lead, inputs address ∨
            writtenSlotRange scratch.base (index + 1) records.size address := by
          rw [recordReads, address, ← literal, retained .rsi (by decide) (by decide), dataBase]
          exact fun _ => record_reads_initialized (stack := stack) wf indexInside
        refine ⟨out, lead ++ tail, actual, ?_, status, rip, sp, running, lengthsAt, frame, exactFrame,
          initialized.prepend_ready readOk, ?_⟩
        · rw [List.length_append]
          unfold limit
          omega
        · have stepFits : ¬ wordLimit ≤ subtreeLength records bytes index := Nat.not_le_of_lt fitRecord
          rw [traceShape_append, recordObserved, observedShape, address, ← literal,
            retained .rsi (by decide) (by decide), dataBase, retained .rsp (by decide) (by decide), stackReg]
          simp only [stepShape, if_neg stepFits, recordShape, measureRecordShape]
      obtain ⟨out, lead, tail, n, noReads, indexShape, actual, done⟩ :=
        measure_index_record (fuel := limit + 2) (tick := tick + 2) nonemptyPC
          (by rwa [guardMem]) guardLive (grants.fetch 0x2b0 3 (by decide)) (grants.fetch 0x2b3 3 (by decide))
          (grants.fetch 0x2b6 4 (by decide)) (grants.fetch 0x2ba 3 (by decide)) afterIndex
      obtain ⟨len, status, rip, sp, running, lengthsAt, frame, exactFrame, initialized, observedShape⟩ := done
      refine ⟨out, lead ++ tail, actual, ?_, status, rip, sp, running, lengthsAt, frame, exactFrame,
        initialized.prepend_empty noReads, by rw [traceShape_append, indexShape, observedShape]⟩
      rw [List.length_append, n]
      omega
    obtain ⟨out, lead, tail, n, noReads, guardShape, actual, done⟩ :=
      measure_loop_guard (fuel := limit + 6) (tick := tick) pc imageLoaded live
        (grants.canonicalCode 0x34e (by decide)) (grants.fetch 0x2a7 3 (by decide))
        (grants.fetch 0x2aa 6 (by decide)) afterGuard
    have fuelEq : limit + 6 + 2 = measureReverseBudget records (index + 1) := by
      unfold limit
      omega
    rw [fuelEq] at actual
    obtain ⟨len, status, rip, sp, running, lengthsAt, frame, exactFrame, initialized, observedShape⟩ := done
    refine ⟨out, lead ++ tail, actual, ?_, status, rip, sp, running, lengthsAt, frame, exactFrame,
      initialized.prepend_empty noReads, ?_⟩
    · rw [List.length_append, n]
      omega
    · rw [traceShape_append, guardShape, observedShape, measureReverseShape]
      simp only [stepShape, recordShape, tailShape, shapeAt, List.append_assoc]
termination_by cursor

end Rlp.X86_64
