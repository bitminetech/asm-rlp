import RlpProofs.ARM64.MeasureProtectedEntry
import RlpProofs.ARM64.MeasureProtectedOverflow
import RlpProofs.ARM64.MeasureTraceBound

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority Preserves)

/-- A sufficient scratch loan with an unrepresentable root returns status 7
under every schedule that preserves the borrowed footprint. -/
theorem measure_overflow_scheduled
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Placement}
    {authority : Authority} {state : Arm64.State}
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (capacity : scratchSize records.size ≤ scratch.bytes)
    (rootOverflow : wordLimit ≤ subtreeLength records bytes 0)
    (preserves : Preserves (place.footprint (.measure items data scratch itemsOffset dataOffset records bytes)) external) :
    let call := Call.measure items data scratch itemsOffset dataOffset records bytes
    ∃ final trace, target.run place authority external call.instructionBound state = some (final, trace) ∧
      trace.length ≤ call.instructionBound ∧ final.status = .Running ∧ final.pc = place.returnAddress ∧
      final.sp = state.sp ∧ call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
      (∀ addr, place.footprint call addr → ¬scratch.Contains addr →
        final.mem.read8 addr = state.mem.read8 addr) := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  let P := place.footprint call
  obtain ⟨_, _, wf, scratchLayout⟩ := entry.2.1
  have native : NativeEntry call place authority state := entry.2.2.2.2
  obtain ⟨initial, setup, path, setupCount, next, active, memory, stack, initialItems, initialData,
    initialScratch, initialCount, initialLink, countFits, code, _, _⟩ :=
    measure_protected_setup entry capacity
  obtain ⟨layout, outsideItems, outsideLeaf, grants⟩ := measure_loop_memory_of_entry entry capacity
  obtain ⟨serial, loopEvents, loopPath, loopCount, live, ret, status, sp, frame⟩ :=
    measure_loop_protected_overflow wf countFits rootOverflow scratchLayout.1 capacity outsideItems outsideLeaf
      (memory.symm ▸ layout) next (memory.symm ▸ native.loaded) active code grants
      initialItems initialData initialScratch initialCount initialLink
  have bound := measure_trace_budget_le wf items data scratch itemsOffset dataOffset
  let trace := setup ++ loopEvents
  have budget : trace.length ≤ call.instructionBound := by
    change measureTraceBudget records ≤ call.instructionBound at bound
    simp only [trace, List.length_append, setupCount]
    unfold measureTraceBudget at bound
    omega
  have protectedRun := path.close loopPath
  obtain ⟨final, run, cpu, cells⟩ :=
    protectedRun.scheduled preserves 0 call.instructionBound budget state rfl (fun _ _ => rfl)
  have resultCode : final.readReg64 .x0 = 7#64 := (congrArg (·.readReg64 .x0) cpu).symm.trans status
  refine ⟨final, trace, run, budget, (congrArg Arm64.State.status cpu).symm.trans live,
    (congrArg Arm64.State.pc cpu).symm.trans ret, (congrArg Arm64.State.sp cpu).symm.trans (sp.trans stack), ?_, ?_⟩
  · have error : rlp_measure records bytes scratch.bytes = .error .lengthOverflow := by
      rw [measure_sufficient records bytes scratch.bytes capacity]
      exact if_pos rootOverflow
    rw [resultCode]
    simp only [call, Call.resultAt, error]
    rfl
  · intro addr owned outside
    have same : final.mem.read8 addr = serial.mem.read8 addr := by simp only [Arm64.Memory.read8, cells addr owned]
    exact same.trans ((frame addr outside).trans (congrArg (·.read8 addr) memory))

end Rlp.ARM64
