import RlpProofs.ARM64.MeasureScheduled
import RlpProofs.PublicSizing

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Function)
open Crypto.Baseline (Preserves)

theorem measure_call {c : Call} (eq : Rlp.Baseline.function c = .measure) :
    ∃ items data scratch itemsOffset dataOffset records bytes,
      c = .measure items data scratch itemsOffset dataOffset records bytes := by
  cases c <;> simp [Rlp.Baseline.function] at eq
  exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- The per-execution field of the public ARM64 measure contract. -/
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
  obtain ⟨final, trace, run, count, _, _, _, correct, fixed, returned, calls, times, safe, disclosed, _, _, _⟩ :=
    measure_scheduled_result entry keeps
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

/-- Identity-scheduled ARM64 measure preserves all bytes outside the caller's
mutable scratch loan. -/
theorem measure_frame_field :
    ∀ c p a s, Rlp.Baseline.Entry target .measure c p a s →
    ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ addr, ¬ p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬ w.Contains addr) →
      target.memory final addr = target.memory s addr := by
  intro c p a s entry final trace run addr _ outside
  obtain ⟨items, data, scratch, itemsOffset, dataOffset, records, bytes, rfl⟩ := measure_call entry.1
  obtain ⟨expected, observations, actual, _, _, _, _, _, _, _, _, _, _, _, frame, _, _⟩ :=
    measure_scheduled_result entry (external := fun _ m => m) (fun _ _ _ _ => rfl)
  have same : final = expected := congrArg Prod.fst (Option.some.inj (run.symm.trans actual))
  subst expected
  exact frame rfl addr (outside scratch (by simp [Call.mutableRegions]))

/-- The registered ARM64 measure status is public on all scheduled paths. -/
theorem measure_public_status
    {c d : Call} {p a s t ex ey}
    (left : Rlp.Baseline.Entry target .measure c p a s) (right : Rlp.Baseline.Entry target .measure d p a t)
    (same : c.samePublic d) (keepLeft : Preserves (p.footprint c) ex) (keepRight : Preserves (p.footprint d) ey)
    {x tx y ty}
    (runX : target.run p a ex c.instructionBound s = some (x, tx))
    (runY : target.run p a ey d.instructionBound t = some (y, ty)) :
    target.status x = target.status y := by
  have successX := measure_execution_field c p a s ex left keepLeft
  have successY := measure_execution_field d p a t ey right keepRight
  obtain ⟨finalX, traceX, stepX, _, resultX, _⟩ := successX
  obtain ⟨finalY, traceY, stepY, _, resultY, _⟩ := successY
  have xeq : x = finalX := congrArg Prod.fst (Option.some.inj (runX.symm.trans stepX))
  have yeq : y = finalY := congrArg Prod.fst (Option.some.inj (runY.symm.trans stepY))
  subst finalX
  subst finalY
  obtain ⟨i, b, w, p0, q, rs, payload, rfl⟩ := measure_call left.1
  obtain ⟨i', b', w', p0', q', rs', payload', rfl⟩ := measure_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  have sameResult := public_measure shape w.bytes
  simp only [Call.resultAt, sameResult] at resultX resultY
  cases h : rlp_measure rs payload' w.bytes with
  | ok value =>
    rw [h] at resultX resultY
    exact (show target.status x = 0 ∧ LengthsAt (target.memory x) w value from resultX).1.trans
      (show target.status y = 0 ∧ LengthsAt (target.memory y) w value from resultY).1.symm
  | error error =>
    rw [h] at resultX resultY
    exact (show target.status x = error.code from resultX).trans
      (show target.status y = error.code from resultY).symm

/-- The ARM64 measure public-output field holds for two arbitrary preserving
schedules. The actual written slots are determined by the public cutoff. -/
theorem measure_public_output_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .measure c p a s → Rlp.Baseline.Entry target .measure d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
    target.run p a ey d.instructionBound u = some (y, ty) →
    ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬c.permitsSecretOutput addr →
      target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p a s u ex ey left right same leftSchedule rightSchedule x tx y ty runX runY
  obtain ⟨items, data, scratch, itemsOffset, dataOffset, records, leftBytes, rfl⟩ := measure_call left.1
  obtain ⟨items', data', scratch', itemsOffset', dataOffset', records', rightBytes, rfl⟩ := measure_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨finalX, traceX, scheduledX, _, _, _, _, _, _, _, _, _, _, _, _, leftEffect, _⟩ :=
    measure_scheduled_result left leftSchedule
  obtain ⟨finalY, traceY, scheduledY, _, _, _, _, _, _, _, _, _, _, _, _, rightEffect, _⟩ :=
    measure_scheduled_result right rightSchedule
  have actualX : (x, tx) = (finalX, traceX) := Option.some.inj (runX.symm.trans scheduledX)
  have actualY : (y, ty) = (finalY, traceY) := Option.some.inj (runY.symm.trans scheduledY)
  have exX : finalX = x := congrArg Prod.fst actualX.symm
  have exY : finalY = y := congrArg Prod.fst actualY.symm
  have etX : traceX = tx := congrArg Prod.snd actualX.symm
  have etY : traceY = ty := congrArg Prod.snd actualY.symm
  subst finalX
  subst finalY
  rw [etX] at leftEffect
  rw [etY] at rightEffect
  intro region member addr borrowed _ before
  have regionEq : region = scratch := by simpa [Call.mutableRegions] using member
  subst region
  have ownedLeft : p.footprint (.measure items data scratch itemsOffset dataOffset records leftBytes) addr :=
    ⟨scratch, by simp [Call.mutableRegions], borrowed⟩
  have ownedRight : p.footprint (.measure items data scratch itemsOffset dataOffset records rightBytes) addr :=
    ⟨scratch, by simp [Call.mutableRegions], borrowed⟩
  have cutoff : measureCallCutoff records leftBytes scratch.bytes = measureCallCutoff records rightBytes scratch.bytes := by
    simp only [measureCallCutoff, cutoff_public shape records.size]
  have sameSlots : addr ∈ tx.flatMap (·.writes) ↔ addr ∈ ty.flatMap (·.writes) := by
    rw [leftEffect.exactSlots, rightEffect.exactSlots, cutoff]
  by_cases written : addr ∈ tx.flatMap (·.writes)
  · obtain ⟨i, lane, iAddress, value⟩ := leftEffect.value addr written
    obtain ⟨j, lane', jAddress, value'⟩ := rightEffect.value addr (sameSlots.mp written)
    have capacity : scratchSize records.size ≤ scratch.bytes := by
      by_contra short
      have hs := leftEffect.exactSlots addr |>.mp written
      rw [measureCallCutoff, if_pos (Nat.lt_of_not_ge short)] at hs
      obtain ⟨k, lo, hi, _⟩ := hs
      omega
    have valid := left.2.1.2.2.2.1
    obtain ⟨rfl, rfl⟩ := measure_slot_unique valid capacity i j lane lane' (iAddress.symm.trans jAddress)
    change x.mem.read8 addr = y.mem.read8 addr
    rw [value, value']
    simp [subtreeLength, public_lengths shape]
  · exact (leftEffect.unchanged addr ownedLeft written).trans
      (before.trans (rightEffect.unchanged addr ownedRight (fun h => written (sameSlots.mpr h))).symm)

end Rlp.ARM64
