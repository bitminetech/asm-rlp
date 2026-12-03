import RlpProofs.ARM64.MeasureLoopOverflow
import RlpProofs.ARM64.MeasureLoopEntry

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Crypto.Baseline (Region Authority)

/-- An unrepresentable root with sufficient scratch returns the reference
overflow status from the full native measure entry and leaves inputs intact. -/
theorem measure_overflow_of_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Rlp.Baseline.Placement}
    {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (capacity : scratchSize records.size ≤ scratch.bytes)
    (rootOverflow : wordLimit ≤ subtreeLength records bytes 0) :
    ∃ final, Arm64.Steps (program place.code.base) state final ∧ final.status = .Running ∧
      final.pc = place.returnAddress ∧ final.sp = state.sp ∧
      (Call.measure items data scratch itemsOffset dataOffset records bytes).resultAt
        (machineMemory final) (final.readReg64 .x0).toNat ∧
      ∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr := by
  obtain ⟨_, _, wf, scratchLayout⟩ := entry.2.1
  have native : NativeEntry _ place authority state := entry.2.2.2.2
  obtain ⟨initial, setup, next, active, wholeMem, stack, tableReg, dataReg, scratchReg,
    countReg, savedLink, countFits⟩ := measure_setup_of_entry entry capacity
  obtain ⟨layout, outsideItems, outsideLeaf, _⟩ := measure_loop_memory_of_entry entry capacity
  obtain ⟨final, loop, live, ret, status, sp, frame⟩ :=
    measure_loop_overflow wf countFits rootOverflow scratchLayout.1 capacity outsideItems outsideLeaf
      (wholeMem.symm ▸ layout) next (wholeMem.symm ▸ native.loaded) active
      tableReg dataReg scratchReg countReg savedLink
  refine ⟨final, steps_then setup loop, live, ret, sp.trans stack, ?_, ?_⟩
  · have error : rlp_measure records bytes scratch.bytes = .error .lengthOverflow := by
      rw [measure_sufficient records bytes scratch.bytes capacity]
      exact if_pos rootOverflow
    rw [status]
    simp only [Call.resultAt, error]
    rfl
  · intro addr outside
    rw [frame addr outside, wholeMem]

/-- Ordinary native execution of the linked ARM64 measure entry agrees with
the reference on all admitted inputs and preserves bytes outside scratch. -/
theorem measure_serial_of_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Rlp.Baseline.Placement}
    {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state) :
    ∃ final, Arm64.Steps (program place.code.base) state final ∧ final.status = .Running ∧
      final.pc = place.returnAddress ∧ final.sp = state.sp ∧
      (Call.measure items data scratch itemsOffset dataOffset records bytes).resultAt
        (machineMemory final) (final.readReg64 .x0).toNat ∧
      ∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr := by
  by_cases short : scratch.bytes < scratchSize records.size
  · obtain ⟨final, steps, live, ret, mem, sp, _, result⟩ := measure_insufficient_scratch entry short
    exact ⟨final, steps, live, ret, sp, result, fun addr _ => congrArg (·.read8 addr) mem⟩
  · by_cases overflow : wordLimit ≤ subtreeLength records bytes 0
    · exact measure_overflow_of_entry entry (Nat.le_of_not_gt short) overflow
    · exact measure_success_of_entry entry (Nat.le_of_not_gt short) (Nat.lt_of_not_ge overflow)

end Rlp.ARM64
