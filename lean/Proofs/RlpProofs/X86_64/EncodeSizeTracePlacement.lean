import RlpProofs.X86_64.EncodeSizeScheduled
import RlpProofs.X86_64.MeasureTraceScope

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

/-- The actual access lanes of the sizing wrapper and nested call satisfy
the original authority and the exact fetch/write classes of the placement. -/
theorem encode_size_trace_placement
    {call : Call} {place : Placement} {authority : Authority} {before out : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .encodeSize call place authority before)
    (allowed : Preserves (place.footprint call) external)
    (run : target.run place authority external call.instructionBound before = some (out, trace)) :
    ∀ event ∈ trace,
      (∀ addr ∈ event.fetched, place.code.Contains addr ∧ authority.executable addr) ∧
      (∀ addr ∈ event.reads, authority.readable addr) ∧
      (∀ addr ∈ event.writes, authority.writable addr ∧ WriteScope place call addr) := by
  obtain ⟨i, d, s, o, io, doff, records, bytes, rfl⟩ := encode_size_call_cases entry.1
  let call := Call.encodeSize i d s o io doff records bytes
  let narrowed := scopedAuthority place call authority
  obtain ⟨actual, events, _, checked, _⟩ := encode_size_scheduled (entry_scope entry) allowed
  have wide := scheduledRun_scope_widen (a := authority) checked
  have same : events = trace := congrArg Prod.snd (Option.some.inj (wide.symm.trans run))
  change scheduledRun place narrowed external call.instructionBound before = _ at checked
  unfold scheduledRun at checked
  cases raw : runUntilReturn place.code.base (permits narrowed) (resume external)
      call.instructionBound 0 0 before with
  | none => rw [raw] at checked; contradiction
  | some pair =>
    obtain ⟨native, steps⟩ := pair
    rw [raw] at checked
    change some (native, steps.map Event.public) = some (actual, events) at checked
    have mapped : steps.map Event.public = events := congrArg Prod.snd (Option.some.inj checked)
    rw [← same, ← mapped]
    intro event member
    obtain ⟨rawEvent, appeared, rfl⟩ := List.mem_map.mp member
    have permits := runUntilReturn_permits raw rawEvent appeared
    exact ⟨fun _ inside => event_fetch_scope permits inside,
      fun _ inside => (event_read_scope permits inside).1,
      fun _ inside => event_write_scope permits inside⟩

end Rlp.X86_64
