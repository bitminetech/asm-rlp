import RlpProofs.X86_64.EncodeStackSafety
import RlpProofs.X86_64.Expected

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Reference Rlp.Layout

theorem encode_execution_field :
    ∀ c p a s external, Entry target .encode c p a s →
    Preserves (p.footprint c) external →
    ∃ final trace, target.run p a external c.instructionBound s = some (final, trace) ∧
      target.returned p s final ∧ c.resultAt (target.memory final) (target.status final) ∧
      trace.length ≤ c.instructionBound ∧ SafeTrace c p a [] trace ∧
      target.callsAndEffects .encode s trace ∧ target.timing s trace ∧ target.disclosures c s final trace ∧
      (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory final addr = target.memory s addr) ∧
      (∀ addr, p.code.Contains addr → target.memory final addr = target.memory s addr) := by
  intro c place authority before schedule entry allowed
  obtain ⟨items, data, scratch, output, iOff, dOff, records, bytes, rfl⟩ := encode_call_cases entry.1
  obtain ⟨final, trace, _, run, _, abi, value, inputs, code, count, effects, timing, shape, _⟩ :=
    encode_scheduled entry allowed
  obtain ⟨_, _, _, _, _, _, _, _, _, nested⟩ := encode_serial entry
  have ready := encode_initialized_public (written := [])
    ((encode_linked_initialized entry nested).mono (fun _ impossible => impossible.elim))
  have stack := encode_linked_stack entry
  rw [← shape] at ready stack
  exact ⟨final, trace, run, abi, value, count, encode_safe_from_history entry allowed run ready stack,
    effects, timing, encode_disclosures entry allowed run, inputs, code⟩

theorem rlp_encode.equal : Expected.rlp_encode :=
  ⟨encode_execution_field, encode_frame_field, encode_public_trace_field, encode_public_output_field⟩

end Rlp.X86_64
