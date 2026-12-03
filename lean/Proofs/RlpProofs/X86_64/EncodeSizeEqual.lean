import RlpProofs.X86_64.EncodeSizeOutput
import RlpProofs.X86_64.EncodeSizePublicTrace
import RlpProofs.X86_64.EncodeSizeTracePlacement
import RlpProofs.X86_64.Expected

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem size_safe_trace
    {call : Call} {place : Placement} {authority : Authority}
    {raw : List Event} {written : List Val}
    (reads : TraceInitialized (entryReadable call place) (fun a => a ∈ written) raw)
    (sites : ∀ e ∈ raw, SizeEventSite place.code.base e)
    (stack : StackTrace place.stack (raw.map Event.public))
    (scope : ∀ e ∈ raw.map Event.public,
      (∀ a ∈ e.fetched, place.code.Contains a ∧ authority.executable a) ∧
      (∀ a ∈ e.reads, authority.readable a) ∧
      (∀ a ∈ e.writes, authority.writable a ∧ WriteScope place call a)) :
    SafeTrace call place authority written (raw.map Event.public) := by
  induction raw generalizing written with
  | nil => trivial
  | cons event tail ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, first, _⟩ := sites event List.mem_cons_self
    obtain ⟨fetch, read, write⟩ := scope event.public List.mem_cons_self
    refine ⟨first, fetch, ?_, write, stack.1, ?_⟩
    · intro a member
      refine ⟨read a member, ?_⟩
      rcases reads.1 a member with (input | header | link) | previouslyWritten
      · exact .inl input
      · exact .inr (.inl header)
      · exact .inr (.inr (.inl link))
      · exact .inr (.inr (.inr previouslyWritten))
    · apply ih _ (fun e h => sites e (.tail _ h)) stack.2 (fun e h => scope e (.tail _ h))
      exact reads.2.mono (fun a => fun
        | .inl wrote => List.mem_append_right _ wrote
        | .inr wrote => List.mem_append_left _ wrote)

private theorem size_effects_timing {place : Placement} {before : Cpu}
    {raw : List Event}
    (pc : before.rip = place.code.base + BitVec.ofNat 64 Routine.encodeSize.offset)
    (loaded : ImageLoaded place.code.base before.mem)
    (facts : ∀ e ∈ raw, SizeEventSite place.code.base e) :
    supportedEffects .encodeSize before (raw.map Event.public) ∧
      scalarTiming before (raw.map Event.public) := by
  have base : before.rip - BitVec.ofNat 64 Routine.encodeSize.offset = place.code.base := by
    rw [pc, BitVec.add_sub_cancel]
  constructor
  · unfold supportedEffects
    change ∀ event ∈ raw.map Event.public, _
    intro event member
    obtain ⟨raw, appears, rfl⟩ := List.mem_map.mp member
    obtain ⟨r, site, form, allowed, belongs, atPC, found, decoded, valid, _, _, _⟩ := facts raw appears
    have fetched : fetchForm place.code.base {before with rip := raw.pc} = some (form, site.length) :=
      (fetchForm_at (state := {before with rip := raw.pc}) loaded atPC found).trans decoded
    refine ⟨r, site, form, allowed, belongs, ?_, ?_, valid⟩
    · change raw.pc = (before.rip - BitVec.ofNat 64 Routine.encodeSize.offset) + _
      rw [base]
      exact atPC
    · change fetchForm (before.rip - BitVec.ofNat 64 Routine.encodeSize.offset) _ = _
      rwa [base]
  · refine ⟨.encodeSize, ?_⟩
    change ∀ event ∈ raw.map Event.public, _
    intro event member
    obtain ⟨raw, appears, rfl⟩ := List.mem_map.mp member
    obtain ⟨r, site, form, allowed, belongs, atPC, found, decoded, valid, width, first, timing⟩ := facts raw appears
    have fetched : fetchForm place.code.base {before with rip := raw.pc} = some (form, site.length) :=
      (fetchForm_at (state := {before with rip := raw.pc}) loaded atPC found).trans decoded
    refine ⟨site.offset, form, site.length, ?_, ?_, width, timing⟩
    · change raw.pc = (before.rip - BitVec.ofNat 64 Routine.encodeSize.offset) + _
      rw [base]
      exact atPC
    · change fetchForm (before.rip - BitVec.ofNat 64 Routine.encodeSize.offset) _ = _
      rwa [base]

private theorem encode_size_execution_field :
    ∀ c p a s external, Entry target .encodeSize c p a s →
    Preserves (p.footprint c) external →
    ∃ final trace, target.run p a external c.instructionBound s = some (final, trace) ∧
      target.returned p s final ∧ c.resultAt (target.memory final) (target.status final) ∧
      trace.length ≤ c.instructionBound ∧ SafeTrace c p a [] trace ∧
      target.callsAndEffects .encodeSize s trace ∧ target.timing s trace ∧ target.disclosures c s final trace ∧
      (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory final addr = target.memory s addr) ∧
      (∀ addr, p.code.Contains addr → target.memory final addr = target.memory s addr) := by
  intro c p a s external entry schedule
  obtain ⟨items, data, scratch, output, io, doff, records, bytes, rfl⟩ := encode_size_call_cases entry.1
  obtain ⟨final, trace, _, run, _, _, abi, reference, inputs, code, bound, _, raw, mapped, facts⟩ :=
    encode_size_scheduled entry schedule
  have scope := encode_size_trace_placement entry schedule run
  have disclosure := encode_size_disclosure entry schedule run
  have native := entry.2.2.2.2
  rw [mapped] at run scope disclosure bound
  obtain ⟨effects, timing⟩ := size_effects_timing native.pc native.loaded facts.sites
  have safety := size_safe_trace (written := []) (facts.realized.mono (fun _ h => h.elim))
    facts.sites facts.stack scope
  exact ⟨final, raw.map Event.public, run, abi, reference, bound, safety, effects, timing, disclosure, inputs, code⟩

theorem rlp_encode_size.equal : Expected.rlp_encode_size :=
  ⟨encode_size_execution_field, encode_size_frame_field, encode_size_public_trace_field,
    encode_size_public_output_field⟩

end Rlp.X86_64
