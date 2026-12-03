import RlpProofs.ARM64.MeasureScheduledSuccess
import RlpProofs.ARM64.MeasureScheduledOverflow
import RlpProofs.ARM64.MeasureShortSafety

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority Preserves)

/-- Every ARM64 measure entry reaches the correct reference result under an
authorized schedule. This includes short scratch and arithmetic overflow. -/
theorem measure_scheduled_result
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Placement}
    {authority : Authority} {state : Arm64.State}
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (preserves : Preserves (place.footprint (.measure items data scratch itemsOffset dataOffset records bytes)) external) :
    let call := Call.measure items data scratch itemsOffset dataOffset records bytes
    ∃ final trace, target.run place authority external call.instructionBound state = some (final, trace) ∧
      trace.length ≤ call.instructionBound ∧ final.status = .Running ∧ final.pc = place.returnAddress ∧
      final.sp = state.sp ∧ call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
      (∀ addr, place.footprint call addr → ¬scratch.Contains addr →
        final.mem.read8 addr = state.mem.read8 addr) := by
  by_cases short : scratch.bytes < scratchSize records.size
  · obtain ⟨final, events, run, ret, result, count, _, _, _, _, _, _⟩ :=
      measure_short_execution entry short preserves
    obtain ⟨final', events', run', _, _, _, _, frame, _, _⟩ :=
      measure_short_scheduled entry short preserves
    have equal : (final, events) = (final', events') := Option.some.inj (run.symm.trans run')
    cases equal
    exact ⟨final, events, run, count, ret.1, ret.2.1, ret.2.2.1, result,
      fun a h _ => frame a h⟩
  · by_cases overflow : wordLimit ≤ subtreeLength records bytes 0
    · exact measure_overflow_scheduled entry (Nat.le_of_not_gt short) overflow preserves
    · exact measure_success_scheduled entry (Nat.le_of_not_gt short) (Nat.lt_of_not_ge overflow) preserves

end Rlp.ARM64
