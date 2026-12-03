import RlpProofs.RISCV64.MeasureSafeExecution
import RlpProofs.RISCV64.MeasureExecution
import RlpProofs.RISCV64.MeasurePublication


namespace Rlp.RISCV64

open Crypto.Baseline (Authority Preserves Memory Region)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement Event)


theorem measure_call {c : Call} (eq : Rlp.Baseline.function c = .measure) :
    ∃ items data scratch itemsOffset dataOffset records bytes,
      c = .measure items data scratch itemsOffset dataOffset records bytes := by
  cases c <;> simp [Rlp.Baseline.function] at eq
  exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- The per-execution field of the public RV64 measure contract. -/
theorem measure_execution_field :
    ∀ c p a s external, Rlp.Baseline.Entry target .measure c p a s →
    Preserves (p.footprint c) external →
    ∃ final trace, target.run p a external c.instructionBound s = some (final, trace) ∧
      target.returned p s final ∧ c.resultAt (target.memory final) (target.status final) ∧
      trace.length ≤ c.instructionBound ∧ Rlp.Baseline.SafeTrace c p a [] trace ∧
      target.callsAndEffects .measure s trace ∧ target.timing s trace ∧ target.disclosures c s final trace ∧
      (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory final addr = target.memory s addr) ∧
      (∀ addr, p.code.Contains addr → target.memory final addr = target.memory s addr) := by
  intro c p a s external entry keeps
  obtain ⟨items, data, scratch, itemsOffset, dataOffset, records, bytes, rfl⟩ := measure_call entry.1
  obtain ⟨final, trace, run, count, returned, correct, fixed, _, safe, calls, times, disclosed⟩ :=
    measure_safe_execution entry.2.1 entry.2.2.1 entry.2.2.2.2 entry.2.2.2.1 keeps
  obtain ⟨_, _, _, _, _, laysOut, _, _, _⟩ := entry.2.2.1
  have separated := laysOut.2
  have scratchBorrow : scratch ∈ p.stack :: (Call.measure items data scratch itemsOffset dataOffset records bytes).mutableRegions := by
    simp [Call.mutableRegions]
  refine ⟨final, trace, run, returned, correct, count, safe, calls, times, disclosed, ?_, ?_⟩
  · intro region member addr belongs
    have out : ¬scratch.Contains addr := by
      intro overlaps
      exact separated scratch scratchBorrow region (List.mem_cons_of_mem _ member) addr ⟨overlaps, belongs⟩
    exact fixed addr ⟨region, by simp [member], belongs⟩ out
  · intro addr belongs
    have out : ¬scratch.Contains addr := by
      intro overlaps
      exact separated scratch scratchBorrow p.code List.mem_cons_self addr ⟨overlaps, belongs⟩
    exact fixed addr ⟨p.code, by simp, belongs⟩ out

/-- Identity-scheduled RV64 measure preserves all bytes outside the caller's
mutable scratch loan. -/
theorem measure_frame_field :
    ∀ c p a s, Rlp.Baseline.Entry target .measure c p a s →
    ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ addr, ¬ p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬ w.Contains addr) →
      target.memory final addr = target.memory s addr := by
  intro c p a s entry final trace run addr _ outside
  obtain ⟨items, data, scratch, itemsOffset, dataOffset, records, bytes, rfl⟩ := measure_call entry.1
  obtain ⟨expected, observations, actual, _, _, _, _, frame, _⟩ :=
    measure_execution entry.2.1 entry.2.2.1 entry.2.2.2.2 (advance := fun _ m => m)
      (fun _ _ _ _ => rfl)
  have same : final = expected := congrArg Prod.fst (Option.some.inj (run.symm.trans actual))
  subst expected
  exact frame rfl addr (outside scratch (by simp [Call.mutableRegions]))

#print axioms measure_execution_field
#print axioms measure_frame_field

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

/-- The status of the completed Sail call depends only on the public encoding
    shape, even when arbitrary independent resumes change unborrowed memory. -/
theorem measure_public_status {c d : Call} {p : Placement} {auth : Authority} {s u : State}
    {ex ey : Nat → Memory → Memory}
    (left : Rlp.Baseline.Entry target .measure c p auth s)
    (right : Rlp.Baseline.Entry target .measure d p auth u)
    (same : c.samePublic d)
    (heldLeft : Preserves (p.footprint c) ex) (heldRight : Preserves (p.footprint d) ey)
    {x y : State} {tx ty : List Rlp.Baseline.Event}
    (leftRun : target.run p auth ex c.instructionBound s = some (x, tx))
    (rightRun : target.run p auth ey d.instructionBound u = some (y, ty)) :
    target.status x = target.status y := by
  cases c with
  | measure items dataRegion scratch itemsOff dataOff rs a =>
    cases d with
    | measure items' dataRegion' scratch' itemsOff' dataOff' rs' b =>
      rcases same with ⟨eq, shape⟩
      cases eq
      obtain ⟨xl, tl, runLeft, _, _, resultLeft, _⟩ :=
        measure_execution left.2.1 left.2.2.1 left.2.2.2.2 heldLeft
      obtain ⟨yr, tr, runRight, _, _, resultRight, _⟩ :=
        measure_execution right.2.1 right.2.2.1 right.2.2.2.2 heldRight
      change target.run p auth ex (2048 * (1 + rs.size)) s = some (x, tx) at leftRun
      change target.run p auth ey (2048 * (1 + rs.size)) u = some (y, ty) at rightRun
      have forceLeft : x = xl := congrArg Prod.fst (Option.some.inj (leftRun.symm.trans runLeft))
      have forceRight : y = yr := congrArg Prod.fst (Option.some.inj (rightRun.symm.trans runRight))
      rw [forceLeft, forceRight]
      simp only [Call.resultAt] at resultLeft resultRight
      rw [← public_measure shape scratch.bytes] at resultRight
      cases observed : rlp_measure rs a scratch.bytes with
      | ok expected =>
        rw [observed] at resultLeft resultRight
        have first : target.status xl = 0 := resultLeft.1
        have second : target.status yr = 0 := resultRight.1
        exact first.trans second.symm
      | error err =>
        rw [observed] at resultLeft resultRight
        exact resultLeft.trans resultRight.symm
    | _ => exact False.elim (by cases right.1)
  | _ => exact False.elim (by cases left.1)

#print axioms measure_public_status

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

/-- Every scratch byte published by measurement is determined by public shape
    and by the corresponding byte supplied by the caller. -/
theorem measure_public_output_field :
    ∀ c d p auth s u ex ey, Rlp.Baseline.Entry target .measure c p auth s →
    Rlp.Baseline.Entry target .measure d p auth u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p auth ex c.instructionBound s = some (x, tx) →
      target.run p auth ey d.instructionBound u = some (y, ty) →
      ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬ c.permitsSecretOutput addr →
        target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p auth s u ex ey left right same keepL keepR x tx y ty ranL ranR region member addr inside noSecrets entrySame
  cases c with
  | measure items dataRegion scratch itemsOff dataOff rs a =>
    cases d with
    | measure items' dataRegion' scratch' itemsOff' dataOff' rs' b =>
      rcases same with ⟨eq, shape⟩
      cases eq
      simp only [Call.mutableRegions, List.mem_singleton] at member
      subst region
      obtain ⟨wordsL, unchangedL⟩ :=
        measure_publication left.2.1 left.2.2.1 left.2.2.2.2 keepL ranL
      obtain ⟨wordsR, unchangedR⟩ :=
        measure_publication right.2.1 right.2.2.1 right.2.2.2.2 keepR ranR
      have cutoff : measureCallCutoff rs a scratch.bytes = measureCallCutoff rs b scratch.bytes := by
        simp only [measureCallCutoff, cutoff_public shape]
      rw [← cutoff] at wordsR unchangedR
      by_cases touched : writtenSlotRange scratch.base (measureCallCutoff rs a scratch.bytes) rs.size addr
      · obtain ⟨j, lower, upper, lane, laneIn, rfl⟩ := touched
        have value : subtreeLength rs a j = subtreeLength rs b j := by
          simp only [subtreeLength, public_lengths shape]
        have aWord := (wordsL j lower upper).2 ⟨lane, laneIn⟩
        have bWord := (wordsR j lower upper).2 ⟨lane, laneIn⟩
        rw [value] at aWord
        exact aWord.trans bWord.symm
      · exact (unchangedL addr inside touched).trans (entrySame.trans (unchangedR addr inside touched).symm)
    | _ => exact False.elim (by cases right.1)
  | _ => exact False.elim (by cases left.1)

#print axioms measure_public_output_field

end Rlp.RISCV64
