import RlpProofs.ARM64.MeasureSum
import RlpProofs.ARM64.MeasureTraceChild

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

private theorem one_child_carries {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset cursor stop total value : Nat}
    (entry : ChildRegisters base items scratch itemsOffset cursor stop total state)
    (more : cursor < stop) (stopFits : stop < 2 ^ 64) (totalFits : total < wordLimit)
    (overflow : wordLimit ≤ total + value)
    (measured : WordAt (machineMemory state) scratch (8 + 8 * cursor) value)
    (readable : state.mem.canRead (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧ after.pc = base + 0x340 ∧ KeepsRegs measureRegs state after ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ lane, lane < 8 → P (scratch + BitVec.ofNat 64 (8 + 8 * cursor + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 5 ∧ (∀ e ∈ trace, e.writes = []) ∧
          ReadsFrom trace (fun a => a ∈ measureSlotBytes scratch cursor) ∧
          trace = (measureChildTestEvents base state.sp ++
            measureChildLoadEvents base state.sp (scratch + BitVec.ofNat 64 (8 + 8 * cursor))) ++
            scalarEvents base state.sp 0x2ec 2) := by
  obtain ⟨tested, testedRun, testedMem, testedStatus, testedStack, testedRegs, testedPC, testTrace⟩ :=
    measure_child_test entry.pc entry.loaded entry.running
  have takesLoad : tested.pc = base + 0x2e8 := by
    rw [testedPC, entry.limit, entry.child, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt stopFits, Nat.mod_eq_of_lt (by omega : cursor < 2 ^ 64), if_neg (by omega)]
  have readEq (r : BitVec 5) : tested.readReg64 (.gpr r) = state.readReg64 (.gpr r) := by
    simp only [Arm64.State.readReg64, testedRegs]
  let read := (tested.writeReg64 .x14 (BitVec.ofNat 64 value)).advancePC
  obtain ⟨loadStep, loadPC⟩ := measure_child_load takesLoad (testedMem.symm ▸ entry.loaded) testedStatus
    ((readEq 6).trans entry.scratchBase) ((readEq 12).trans entry.child)
    (by simpa [machineMemory, testedMem] using measured) (testedMem.symm ▸ readable)
  have oldSum : read.readReg64 .x13 = BitVec.ofNat 64 total := by
    simp (config := {decide := true}) [read, Arm64.Reg.x13, Arm64.Reg.x14]
    exact (readEq 13).trans entry.sum
  have childValue : read.readReg64 .x14 = BitVec.ofNat 64 value := by
    simp (config := {decide := true}) [read, Arm64.Reg.x14]
  have readMem : read.mem = state.mem := testedMem
  have readRunning : read.status = .Running := testedStatus
  obtain ⟨after, addedRun, addedMem, addedStatus, addedStack, addedRegs, addedPC, addTrace⟩ :=
    CarrySite.childSum.step (state := read) loadPC (readMem.symm ▸ entry.loaded) readRunning
  have doCarry : 2 ^ 64 ≤ (read.readReg64 .x13).toNat + (read.readReg64 .x14).toNat := by
    rw [oldSum, childValue, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show total < 2 ^ 64 from totalFits),
      Nat.mod_eq_of_lt (show value < 2 ^ 64 from measured.1)]
    exact overflow
  change after.pc = (if 2 ^ 64 ≤ (read.readReg64 .x13).toNat + (read.readReg64 .x14).toNat then
    base + 0x340 else base + 0x2f4) at addedPC
  rw [if_pos doCarry] at addedPC
  have loadKeeps : KeepsRegs measureRegs tested read :=
    (KeepsRegs.word_write 14 _ (by decide)).trans (KeepsRegs.of_regfile rfl)
  have addKeeps : KeepsRegs measureRegs read after :=
    (KeepsRegs.word_write 13 _ (by decide)).trans (KeepsRegs.of_regfile addedRegs)
  refine ⟨after, steps_then testedRun (.step loadStep addedRun), addedMem.trans readMem,
    addedStack.trans testedStack, addedStatus, addedPC,
    (KeepsRegs.of_regfile testedRegs).trans (loadKeeps.trans addKeeps), ?_⟩
  intro P ret code scratchGrant
  obtain ⟨test, head, headCount, headAccess, actualHead⟩ := testTrace (ret := ret) code
  obtain ⟨event, middle, _, eventRead, noWrite, _, actualLoad⟩ := measure_child_load_trace (ret := ret) takesLoad
    (testedMem.symm ▸ entry.loaded) testedStatus code ((readEq 6).trans entry.scratchBase)
    ((readEq 12).trans entry.child) (by simpa [machineMemory, testedMem] using measured)
    (testedMem.symm ▸ readable) (by
      intro addr member
      obtain ⟨lane, fits, rfl⟩ := List.mem_map.mp member
      exact scratchGrant lane (List.mem_range.mp fits))
  obtain ⟨carry, tail, tailCount, tailAccess, actualTail⟩ := addTrace (ret := ret) code
  refine ⟨(test ++ [event]) ++ carry, (head.append middle).append tail,
    by simp [headCount, tailCount], ?_, ?_, ?_⟩
  · intro e membership
    rcases List.mem_append.mp membership with earlier | last
    · rcases List.mem_append.mp earlier with initial | current
      · exact (headAccess e initial).2
      · simpa [List.mem_singleton.mp current] using noWrite
    · exact (tailAccess e last).2
  · exact ((ReadsFrom.no_reads fun e h => (headAccess e h).1).append
      (.of_flatMap (by simpa using eventRead) (fun _ h => h))).append (.no_reads fun e h => (tailAccess e h).1)
  · have readSP : read.sp = state.sp := testedStack
    rw [actualHead, actualLoad, actualTail, testedStack, readSP]
    rfl

/-- An unrepresentable child sum is detected on the first overflowing addition.
Every child that was already measured still fits in its individual slot. -/
theorem measure_child_sum_overflow {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset cursor stop total : Nat} {records : Array Record} {data : ByteArray}
    (partition : Partition records cursor stop) (stopFits : stop < 2 ^ 64)
    (entry : ChildRegisters base items scratch itemsOffset cursor stop total state)
    (reads : ChildInputs items scratch itemsOffset cursor stop records data state)
    (totalFits : total < wordLimit) (overflow : wordLimit ≤ total + childSum records data cursor stop) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧ after.pc = base + 0x340 ∧ KeepsRegs measureRegs state after ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ i, cursor ≤ i → i < stop → ∀ lane, lane < 8 →
          P (items + BitVec.ofNat 64 (itemsOffset + 32 * i + 24 + lane))) →
        (∀ i, cursor ≤ i → i < stop → ∀ lane, lane < 8 →
          P (scratch + BitVec.ofNat 64 (8 + 8 * i + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧
          trace.length ≤ 9 * (childIndices records cursor stop).length ∧
          (∀ e ∈ trace, e.writes = []) ∧
          ReadsFrom trace (childReadable items scratch itemsOffset cursor cursor stop) ∧
          trace = measureChildrenEvents base state.sp items scratch itemsOffset records data
            (childIndices records cursor stop) total) := by
  induction partition generalizing state total with
  | done stop =>
    rw [childSum_done, Nat.add_zero] at overflow
    exact (Nat.not_le_of_lt totalFits overflow).elim
  | @next cursor limit inside positive rest ih =>
    have restOrdered := rest.ordered
    have more : cursor < limit := by omega
    obtain ⟨countWord, lengthWord, readRecord, readLength⟩ := reads cursor (Nat.le_refl _) more
    by_cases firstCarries : wordLimit ≤ total + subtreeLength records data cursor
    · obtain ⟨after, steps, memory, stack, live, ret, kept, traced⟩ :=
        one_child_carries entry more stopFits totalFits firstCarries lengthWord readLength
      refine ⟨after, steps, memory, stack, live, ret, kept, ?_⟩
      intro P retAddr code _ scratchGrant
      obtain ⟨trace, path, count, writes, reads, actual⟩ := traced (ret := retAddr) code (scratchGrant cursor (Nat.le_refl _) more)
      refine ⟨trace, path, ?_, writes, reads.mono ?_, ?_⟩
      · rw [count, childIndices, if_pos more, List.length_cons]
        omega
      · intro addr h
        refine ⟨cursor, more, Or.inr ⟨Nat.le_refl _, ?_⟩⟩
        unfold measureSlotBytes at h
        simpa [measureByteRange, BitVec.ofNat_add, BitVec.add_assoc] using h
      · rw [actual, childIndices, if_pos more, measureChildrenEvents, if_pos firstCarries, List.append_nil]
    · have fits := Nat.lt_of_not_ge firstCarries
      obtain ⟨after, one, memory, stack, updated, kept, oneTrace⟩ :=
        measure_child_iteration entry more stopFits fits countWord lengthWord readRecord readLength
      have laterReads : ChildInputs items scratch itemsOffset (cursor + (recordAt records cursor).items)
          limit records data after := by
        intro i lower upper
        simpa [machineMemory, memory] using reads i (by omega) upper
      rw [childSum_next data more positive, ← Nat.add_assoc] at overflow
      obtain ⟨final, tail, unchanged, sp, live, nextPC, retained, restTrace⟩ := ih stopFits updated laterReads fits overflow
      refine ⟨final, steps_then one tail, unchanged.trans memory, sp.trans stack, live, nextPC,
        kept.trans retained, ?_⟩
      intro P ret code recordGrant scratchGrant
      obtain ⟨first, head, headCount, firstReads, firstWrites, headEvents⟩ := oneTrace (ret := ret) code
        (recordGrant cursor (Nat.le_refl _) more) (scratchGrant cursor (Nat.le_refl _) more)
      obtain ⟨last, rest, tailCount, restWrites, restReads, tailEvents⟩ := restTrace (ret := ret) code
        (fun i lo hi => recordGrant i (by omega) hi) (fun i lo hi => scratchGrant i (by omega) hi)
      refine ⟨first ++ last, head.append rest, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, headCount]
        conv_rhs => rw [childIndices, if_pos more, Nat.max_eq_right positive, List.length_cons]
        omega
      · intro e h
        exact (List.mem_append.mp h).elim (firstWrites e) (restWrites e)
      · have readHead : ReadsFrom first (childReadable items scratch itemsOffset cursor cursor limit) :=
          ReadsFrom.of_flatMap firstReads (fun _ h => ⟨cursor, more,
            (List.mem_append.mp h).elim (fun hh => Or.inr ⟨Nat.le_refl _, hh⟩)
              (fun hh => Or.inl ⟨Nat.le_refl _, hh⟩)⟩)
        refine readHead.append (ReadsFrom.mono restReads ?_)
        intro addr read
        obtain ⟨i, inside, property⟩ := read
        exact ⟨i, inside, property.elim (fun h => Or.inl ⟨by have := h.1; omega, h.2⟩)
          (fun h => Or.inr ⟨by have := h.1; omega, h.2⟩)⟩
      · rw [headEvents, tailEvents, stack]
        conv_rhs => rw [childIndices, if_pos more, Nat.max_eq_right positive]
        rw [measureChildrenEvents, if_neg firstCarries, List.append_assoc]

end Rlp.ARM64
