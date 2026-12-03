import RlpProofs.X86_64.MeasureScheduled
import RlpProofs.X86_64.MeasureSites
import RlpProofs.PublicSizing

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem measure_call {c : Call} (eq : function c = .measure) :
    ∃ items data scratch itemOffset dataOffset records bytes,
      c = .measure items data scratch itemOffset dataOffset records bytes := by
  cases c <;> simp [function] at eq
  exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- Every terminating measure execution uses the SysV ABI return state and
the verified instruction sites of the linked routine. -/
theorem measure_return_effects_timing {c : Call} {p : Placement} {a : Authority} {s out : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .measure c p a s) (schedule : Preserves (p.footprint c) external)
    (actual : target.run p a external c.instructionBound s = some (out, trace)) :
    target.returned p s out ∧ target.callsAndEffects .measure s trace ∧ target.timing s trace := by
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call entry.1
  obtain ⟨final, events, run, _, saved, stack, live, _, _⟩ := measure_scheduled entry schedule
  have same : (out, trace) = (final, events) := Option.some.inj (actual.symm.trans run)
  cases same
  have native := entry.2.2.2.2
  obtain ⟨direction, callee, effects, timing, _⟩ :=
    measure_trace_effects_timing native.pc native.loaded actual
  exact ⟨⟨saved, stack, callee, direction.trans native.df, live⟩, effects, timing⟩

/-- Identity-scheduled measure preserves all memory outside the caller's
scratch region. -/
theorem measure_frame_field :
    ∀ c p a s, Entry target .measure c p a s →
    ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ addr, ¬ p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬ w.Contains addr) →
      target.memory final addr = target.memory s addr := by
  intro c p a s entry final trace actual addr _ outside
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call entry.1
  by_cases short : scratch.bytes < scratchSize records.size
  · obtain ⟨out, events, run, _, _, _, same, _, _, _⟩ := measure_insufficient_target entry short
    have equal : final = out := congrArg Prod.fst (Option.some.inj (actual.symm.trans run))
    change final.mem.read addr = s.mem.read addr
    rw [equal, same]
  · have enough : scratchSize records.size ≤ scratch.bytes := by omega
    by_cases fits : subtreeLength records bytes 0 < wordLimit
    · obtain ⟨out, _, run, _, _, _, _, _, frame, _⟩ := measure_success_entry entry enough fits
      have equal : final = out := congrArg Prod.fst (Option.some.inj (actual.symm.trans run))
      exact equal ▸ frame addr (outside scratch (by simp [Call.mutableRegions]))
    · obtain ⟨out, _, run, _, _, _, _, _, frame, _⟩ :=
        measure_overflow_entry entry enough (Nat.le_of_not_gt fits)
      have equal : final = out := congrArg Prod.fst (Option.some.inj (actual.symm.trans run))
      exact equal ▸ frame addr (outside scratch (by simp [Call.mutableRegions]))

/-- The measure return status depends on the public sizing shape and capacity. -/
theorem measure_public_status
    {c d : Call} {p : Placement} {a : Authority} {s u : Cpu}
    {ex ey : Nat → Memory → Memory}
    (left : Entry target .measure c p a s) (right : Entry target .measure d p a u)
    (same : c.samePublic d) (keepLeft : Preserves (p.footprint c) ex) (keepRight : Preserves (p.footprint d) ey)
    {x y : Cpu} {tx ty : List Rlp.Baseline.Event}
    (runX : target.run p a ex c.instructionBound s = some (x, tx))
    (runY : target.run p a ey d.instructionBound u = some (y, ty)) :
    target.status x = target.status y := by
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call left.1
  obtain ⟨items', data', scratch', iOff', dOff', records', bytes', rfl⟩ := measure_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨finalX, _, foundX, resultX, _⟩ := measure_scheduled left keepLeft
  obtain ⟨finalY, _, foundY, resultY, _⟩ := measure_scheduled right keepRight
  have xeq : x = finalX := congrArg Prod.fst (Option.some.inj (runX.symm.trans foundX))
  have yeq : y = finalY := congrArg Prod.fst (Option.some.inj (runY.symm.trans foundY))
  subst finalX
  subst finalY
  have sameResult := public_measure shape scratch.bytes
  simp only [Call.resultAt, sameResult] at resultX resultY
  cases reference : rlp_measure records bytes' scratch.bytes with
  | ok lengths =>
    rw [reference] at resultX resultY
    change target.status x = 0 ∧ LengthsAt (target.memory x) scratch lengths at resultX
    change target.status y = 0 ∧ LengthsAt (target.memory y) scratch lengths at resultY
    exact resultX.1.trans resultY.1.symm
  | error err =>
    rw [reference] at resultX resultY
    change target.status x = err.code at resultX
    change target.status y = err.code at resultY
    exact resultX.trans resultY.symm

/-- Borrowed output bytes agree across schedules when the caller supplies
the same public shape and the same initial value at that byte. -/
theorem measure_public_output_field :
    ∀ c d p a s u ex ey, Entry target .measure c p a s → Entry target .measure d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
    target.run p a ey d.instructionBound u = some (y, ty) →
    ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬ c.permitsSecretOutput addr →
      target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p a s u ex ey left right same leftSchedule rightSchedule x tx y ty runX runY
  obtain ⟨items, data, scratch, iOff, dOff, records, leftBytes, rfl⟩ := measure_call left.1
  obtain ⟨items', data', scratch', iOff', dOff', records', rightBytes, rfl⟩ := measure_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨finalX, traceX, scheduledX, _, _, _, _, _, _, leftSuffix, leftFrame, _⟩ :=
    measure_scheduled left leftSchedule
  obtain ⟨finalY, traceY, scheduledY, _, _, _, _, _, _, rightSuffix, rightFrame, _⟩ :=
    measure_scheduled right rightSchedule
  have actualX : (x, tx) = (finalX, traceX) := Option.some.inj (runX.symm.trans scheduledX)
  have actualY : (y, ty) = (finalY, traceY) := Option.some.inj (runY.symm.trans scheduledY)
  cases actualX
  cases actualY
  intro region member addr borrowed _ before
  have regionEq : region = scratch := by simpa [Call.mutableRegions] using member
  subst region
  have inLeft : p.footprint (.measure items data scratch iOff dOff records leftBytes) addr :=
    ⟨scratch, by simp [Call.mutableRegions], borrowed⟩
  have inRight : p.footprint (.measure items data scratch iOff dOff records rightBytes) addr :=
    ⟨scratch, by simp [Call.mutableRegions], borrowed⟩
  have cutoff : measureCallCutoff records leftBytes scratch.bytes = measureCallCutoff records rightBytes scratch.bytes := by
    simp only [measureCallCutoff, cutoff_public shape]
  rw [← cutoff] at rightSuffix rightFrame
  change x.mem.read addr = y.mem.read addr
  by_cases written : writtenSlotRange scratch.base (measureCallCutoff records leftBytes scratch.bytes) records.size addr
  · obtain ⟨i, start, stop, lane, inside, rfl⟩ := written
    have li : i < (lengths records leftBytes).size := by simpa only [lengths_size]
    have ri : i < (lengths records rightBytes).size := by simpa only [lengths_size]
    have sameLength : (lengths records leftBytes)[i] = (lengths records rightBytes)[i] := by
      simp only [public_lengths shape]
    have xl := (leftSuffix ⟨i, li⟩ start).2 ⟨lane, inside⟩
    have yl := (rightSuffix ⟨i, ri⟩ start).2 ⟨lane, inside⟩
    exact xl.trans (by rw [sameLength]; exact yl.symm)
  · exact (leftFrame addr inLeft written).trans (before.trans (rightFrame addr inRight written).symm)

/-- The measure disclosure contract includes the preserved scratch header on
all three outcomes, including an overflow after writing a suffix. -/
theorem measure_disclosure_field {c : Call} {p : Placement} {a : Authority} {s out : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .measure c p a s) (schedule : Preserves (p.footprint c) external)
    (actual : target.run p a external c.instructionBound s = some (out, trace)) :
    target.disclosures c s out trace := by
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call entry.1
  obtain ⟨final, events, run, result, _, _, _, _, _, _, frame, _⟩ := measure_scheduled entry schedule
  have same : (out, trace) = (final, events) := Option.some.inj (actual.symm.trans run)
  cases same
  refine ⟨result, ?_⟩
  intro address header
  have sized : Sized s.mem.read scratch := entry.2.1.2.2.2
  have within : scratch.Contains address := by
    obtain ⟨lo, hi⟩ := header
    have enough : 8 ≤ scratch.bytes := sized.2.2.1
    exact ⟨lo, Nat.lt_of_lt_of_le hi (Nat.add_le_add_left enough _)⟩
  apply frame address ⟨scratch, by simp [Call.mutableRegions], within⟩
  by_cases short : scratch.bytes < scratchSize records.size
  · rw [measureCallCutoff, if_pos short]
    rintro ⟨_, start, stop, _⟩
    omega
  · exact writtenSlot_header_disjoint sized (Nat.le_of_not_gt short) header

end Rlp.X86_64
