import RlpProofs.ARM64.MeasureChild
import RlpProofs.ChildSum

namespace Rlp.ARM64

open Rlp.Reference Rlp.Layout

def ChildInputs (items scratch : Addr) (itemsOffset cursor stop : Nat)
    (records : Array Record) (data : ByteArray) (state : Arm64.State) : Prop :=
  ∀ i, cursor ≤ i → i < stop →
    WordAt (machineMemory state) items (itemsOffset + 32 * i + 24) (recordAt records i).items ∧
    WordAt (machineMemory state) scratch (8 + 8 * i) (subtreeLength records data i) ∧
    state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * i + 24)) 8 = true ∧
    state.mem.canRead (scratch + BitVec.ofNat 64 (8 + 8 * i)) 8 = true

/-- Execute the direct-child sum loop on representable arithmetic. Positive
subtree counts drive the actual PC loop, and the running accumulator reaches
the reference child sum before the list header code starts. -/
theorem measure_child_sum {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset cursor stop total : Nat} {records : Array Record} {data : ByteArray}
    (partition : Partition records cursor stop) (stopFits : stop < 2 ^ 64)
    (entry : ChildRegisters base items scratch itemsOffset cursor stop total state)
    (reads : ChildInputs items scratch itemsOffset cursor stop records data state)
    (fits : total + childSum records data cursor stop < wordLimit) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧ after.pc = base + 0x304 ∧
      after.readReg64 .x13 = BitVec.ofNat 64 (total + childSum records data cursor stop) ∧
      KeepsRegs measureRegs state after := by
  induction partition generalizing state total with
  | done stop =>
    obtain ⟨after, ran, memory, running, stack, registers, next⟩ :=
      measure_child_test entry.pc entry.loaded entry.running
    rw [entry.child, entry.limit, if_pos (Nat.le_refl _)] at next
    have sum : after.readReg64 .x13 = state.readReg64 .x13 := by
      simp [Arm64.State.readReg64, registers]
    refine ⟨after, ran, memory, stack, running, next, ?_, KeepsRegs.of_regfile registers⟩
    rw [sum, entry.sum, childSum_done, Nat.add_zero]
  | @next cursor limit inside positive rest ih =>
    have restOrdered := rest.ordered
    have more : cursor < limit := by omega
    have ⟨countWord, lengthWord, readRecord, readLength⟩ := reads cursor (Nat.le_refl _) more
    have ⟨oneFits, accounting⟩ :=
      child_add_fits (rs := records) (data := data) (acc := total) more positive rfl fits
    obtain ⟨after, one, memory, stack, updated, kept⟩ := measure_child_iteration entry more
      stopFits oneFits countWord lengthWord readRecord readLength
    have laterReads : ChildInputs items scratch itemsOffset (cursor + (recordAt records cursor).items)
        limit records data after := by
      intro i lower upper
      simpa [machineMemory, memory] using reads i (by omega) upper
    have laterFits : total + subtreeLength records data cursor +
        childSum records data (cursor + (recordAt records cursor).items) limit < wordLimit := by
      rw [accounting]
      exact fits
    obtain ⟨final, steps, frame, finalSP, running, next, result, retained⟩ := ih stopFits updated laterReads laterFits
    rw [accounting] at result
    exact ⟨final, steps_then one steps, frame.trans memory, finalSP.trans stack, running, next, result, kept.trans retained⟩

end Rlp.ARM64
