import RlpProofs.X86_64.MeasureTraceScope
import RlpProofs.X86_64.MeasureTracePublic
import RlpProofs.X86_64.Expected

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem measure_call {c : Call} (eq : function c = .measure) :
    ∃ items data scratch itemOffset dataOffset records bytes,
      c = .measure items data scratch itemOffset dataOffset records bytes := by
  cases c <;> simp [function] at eq
  exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- The published scheduled trace has the verified canonical sequence of
linked events, with the stack cursor restored from the public placement. -/
theorem measure_canonical_trace
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {state out : Cpu} {trace : List Rlp.Baseline.Event}
    {external : Nat → Memory → Memory}
    (entry : Entry target .measure
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    (schedule : Preserves (place.footprint (.measure items data scratch itemOffset dataOffset records bytes)) external)
    (run : target.run place authority external
      (Call.measure items data scratch itemOffset dataOffset records bytes).instructionBound state =
        some (out, trace)) :
    trace =
      (measureCallShape place.code.base items.base data.base scratch.base place.stack.base
        itemOffset dataOffset scratch.bytes records bytes).map (Event.restorePublic place.stack.base) := by
  obtain ⟨actual, events, scheduled, _, _, _, _, _, _, _, _, raw, mapped, _, shape⟩ :=
    measure_scheduled entry schedule
  have eq : events = trace := congrArg Prod.snd (Option.some.inj (scheduled.symm.trans run))
  have native := entry.2.2.2.2
  obtain ⟨_, _, _, _, stack⟩ := measure_trace_effects_timing native.pc native.loaded run
  have stackSize : place.stack.bytes = 8 := entry.2.2.2.1
  have stackEq : state.regs.get .rsp = place.stack.base := by
    apply BitVec.eq_of_toNat_eq
    have top := native.stackTop
    omega
  have constant : ∀ ev ∈ raw.map Event.public, ev.sp = place.stack.base := by
    rw [mapped, eq]
    exact fun ev member => (stack ev member).1.trans stackEq
  have reconstructed := restorePublic_of_stack constant
  rw [shape, stackEq, mapped, eq] at reconstructed
  exact reconstructed.symm

/-- The actual linked x86-64 measurement traces depend only on public inputs,
including the native bit scan timing operands. -/
theorem measure_public_trace_field :
    ∀ c d p a s u ex ey, Entry target .measure c p a s → Entry target .measure d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
    target.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d p a s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  have status := measure_public_status left right same keepLeft keepRight runX runY
  refine ⟨?_, status⟩
  obtain ⟨items, data, scratch, iOff, dOff, records, leftBytes, rfl⟩ := measure_call left.1
  obtain ⟨items', data', scratch', iOff', dOff', records', rightBytes, rfl⟩ := measure_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  rw [measure_canonical_trace left keepLeft runX, measure_canonical_trace right keepRight runY]
  exact congrArg (List.map (Event.restorePublic p.stack.base))
    (measure_call_shape_public p.code.base items.base data.base scratch.base p.stack.base
      iOff dOff scratch.bytes shape)

theorem rlp_measure.equal : Expected.rlp_measure :=
  ⟨measure_execution_field, measure_frame_field, measure_public_trace_field, measure_public_output_field⟩

end Rlp.X86_64
