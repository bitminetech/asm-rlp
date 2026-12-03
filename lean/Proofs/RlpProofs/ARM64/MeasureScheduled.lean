import RlpProofs.ARM64.MeasureScheduledSuccess
import RlpProofs.ARM64.MeasureScheduledOverflow
import RlpProofs.ARM64.MeasureShortSafety

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority Preserves)

def measureCallEvents (base sp : Addr) (items data scratch : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) : List Rlp.Baseline.Event :=
  if scratch.bytes < scratchSize records.size then
    shortMeasureEvents base sp items.base data.base scratch.base
  else measureSetupEvents base sp items.base data.base scratch.base ++
    measureLoopEvents base sp items.base (data.base + BitVec.ofNat 64 dataOffset) scratch.base
      itemsOffset records bytes records.size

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
        final.mem.read8 addr = state.mem.read8 addr) ∧
      returned place state final ∧ callsAndEffects .measure state trace ∧ timing state trace ∧
      Rlp.Baseline.SafeTrace call place authority [] trace ∧ disclosures call state final trace ∧
      (external = (fun _ m => m) → ∀ addr, ¬scratch.Contains addr →
        final.mem.read8 addr = state.mem.read8 addr) ∧
      MeasurePublicWriteEffects (place.footprint call) scratch records bytes state final trace ∧
      trace = measureCallEvents place.code.base state.sp items data scratch itemsOffset dataOffset records bytes := by
  by_cases short : scratch.bytes < scratchSize records.size
  · obtain ⟨final, events, run, ret, result, count, safe, confined, stableTime, disclosure, _, _⟩ :=
      measure_short_execution entry short preserves
    obtain ⟨final', events', run', _, noWrites, _, _, frame, actualEvents, identity⟩ :=
      measure_short_scheduled entry short preserves
    have equal : (final, events) = (final', events') := Option.some.inj (run.symm.trans run')
    cases equal
    refine ⟨final, events, run, count, ret.1, ret.2.1, ret.2.2.1, result,
      (fun a h _ => frame a h), ret, confined, stableTime, safe, disclosure,
      (fun h a _ => congrArg (·.read8 a) (identity h)), ?_, by rwa [measureCallEvents, if_pos short]⟩
    have erased : events.flatMap (·.writes) = [] := List.flatMap_eq_nil_iff.mpr noWrites
    refine ⟨?_, fun addr owned _ => frame addr owned, ?_⟩
    · rw [measureCallCutoff, if_pos short]
      exact written_slots_empty erased
    · intro addr wasWritten
      rw [erased] at wasWritten
      exact (List.not_mem_nil wasWritten).elim
  · by_cases overflow : wordLimit ≤ subtreeLength records bytes 0
    · simpa only [measureCallEvents, if_neg short] using
        measure_overflow_scheduled entry (Nat.le_of_not_gt short) overflow preserves
    · simpa only [measureCallEvents, if_neg short] using
        measure_success_scheduled entry (Nat.le_of_not_gt short) (Nat.lt_of_not_ge overflow) preserves

end Rlp.ARM64
