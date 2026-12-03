import RlpProofs.ARM64.MeasureSum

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
      after.status = .Running ∧ after.pc = base + 0x340 ∧ KeepsRegs measureRegs state after := by
  obtain ⟨tested, testedRun, testedMem, testedStatus, testedStack, testedRegs, testedPC⟩ :=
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
  obtain ⟨after, addedRun, addedMem, addedStatus, addedStack, addedRegs, addedPC⟩ :=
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
  exact ⟨after, steps_then testedRun (.step loadStep addedRun), addedMem.trans readMem,
    addedStack.trans testedStack, addedStatus, addedPC,
    (KeepsRegs.of_regfile testedRegs).trans (loadKeeps.trans addKeeps)⟩

/-- An unrepresentable child sum is detected on the first overflowing addition.
Every child that was already measured still fits in its individual slot. -/
theorem measure_child_sum_overflow {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset cursor stop total : Nat} {records : Array Record} {data : ByteArray}
    (partition : Partition records cursor stop) (stopFits : stop < 2 ^ 64)
    (entry : ChildRegisters base items scratch itemsOffset cursor stop total state)
    (reads : ChildInputs items scratch itemsOffset cursor stop records data state)
    (totalFits : total < wordLimit) (overflow : wordLimit ≤ total + childSum records data cursor stop) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧ after.pc = base + 0x340 ∧ KeepsRegs measureRegs state after := by
  induction partition generalizing state total with
  | done stop =>
    rw [childSum_done, Nat.add_zero] at overflow
    exact (Nat.not_le_of_lt totalFits overflow).elim
  | @next cursor limit inside positive rest ih =>
    have restOrdered := rest.ordered
    have more : cursor < limit := by omega
    obtain ⟨countWord, lengthWord, readRecord, readLength⟩ := reads cursor (Nat.le_refl _) more
    by_cases firstCarries : wordLimit ≤ total + subtreeLength records data cursor
    · exact one_child_carries entry more stopFits totalFits firstCarries lengthWord readLength
    · have fits := Nat.lt_of_not_ge firstCarries
      obtain ⟨after, one, memory, stack, updated, kept⟩ :=
        measure_child_iteration entry more stopFits fits countWord lengthWord readRecord readLength
      have laterReads : ChildInputs items scratch itemsOffset (cursor + (recordAt records cursor).items)
          limit records data after := by
        intro i lower upper
        simpa [machineMemory, memory] using reads i (by omega) upper
      rw [childSum_next data more positive, ← Nat.add_assoc] at overflow
      obtain ⟨final, tail, unchanged, sp, live, nextPC, retained⟩ := ih stopFits updated laterReads fits overflow
      exact ⟨final, steps_then one tail, unchanged.trans memory, sp.trans stack, live, nextPC,
        kept.trans retained⟩

end Rlp.ARM64
