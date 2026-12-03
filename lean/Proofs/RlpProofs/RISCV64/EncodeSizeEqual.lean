import RlpProofs.RISCV64.EncodeSizeExecution
import RlpProofs.RISCV64.EncodeSizePublicResult
import RlpProofs.RISCV64.EncodeSizeDisclosure
import RlpProofs.RISCV64.LinkedTraceRecover
import RlpProofs.RISCV64.Expected

namespace Rlp.RISCV64

open Crypto.Baseline (Authority Memory Preserves Region)
open Rlp.Baseline (Event Placement SafeTrace)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem encode_size_execution_field :
    ∀ c p a s external, Rlp.Baseline.Entry target .encodeSize c p a s →
    Preserves (p.footprint c) external →
    ∃ final trace, target.run p a external c.instructionBound s = some (final, trace) ∧
      target.returned p s final ∧ c.resultAt (target.memory final) (target.status final) ∧
      trace.length ≤ c.instructionBound ∧ SafeTrace c p a [] trace ∧
      target.callsAndEffects .encodeSize s trace ∧ target.timing s trace ∧ target.disclosures c s final trace ∧
      (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory final addr = target.memory s addr) ∧
      (∀ addr, p.code.Contains addr → target.memory final addr = target.memory s addr) := by
  intro c p a s external entry preserves
  obtain ⟨items, data, scratch, out, io, bo, rs, bytes, rfl⟩ := encode_size_call entry.1
  let c := Call.encodeSize items data scratch out io bo rs bytes
  obtain ⟨final, trace, run, steps, returned, result, supported, timing, stable, _, _, scratchStable, declined, _, _, safe⟩ :=
    encode_size_execution entry.2.1 entry.2.2.1 entry.2.2.2.2 entry.2.2.2.1 preserves
  have borrowApart := entry.2.2.1.2.2.2.2.2.1.2
  have separated (r : Region) (mem : r ∈ p.code :: c.inputs) (addr : Crypto.RISCV64.Addr)
      (inside : r.Contains addr) : ¬p.stack.Contains addr ∧ ¬scratch.Contains addr ∧ ¬out.Contains addr := by
    refine ⟨?_, ?_, ?_⟩
    · intro haveStack
      exact borrowApart p.stack List.mem_cons_self r mem addr ⟨haveStack, inside⟩
    · intro haveScratch
      exact borrowApart scratch (by simp [c, Call.mutableRegions]) r mem addr ⟨haveScratch, inside⟩
    · intro haveOut
      exact borrowApart out (by simp [c, Call.mutableRegions]) r mem addr ⟨haveOut, inside⟩
  refine ⟨final, trace, run, returned, result, steps, safe, supported, timing,
    encode_size_disclosure entry.2.1 result scratchStable declined, ?_, ?_⟩
  · intro region member addr inside
    obtain ⟨h1,h2,h3⟩ := separated region (List.mem_cons_of_mem _ member) addr inside
    exact stable addr ⟨region, by simp [member], inside⟩ h1 h2 h3
  · intro addr inside
    obtain ⟨h1,h2,h3⟩ := separated p.code List.mem_cons_self addr inside
    exact stable addr ⟨p.code, List.mem_cons_self, inside⟩ h1 h2 h3

theorem encode_size_public_trace_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .encodeSize c p a s →
      Rlp.Baseline.Entry target .encodeSize d p a u →
      c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
      ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
        target.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d p auth s u ex ey left right same keepL keepR x tx y ty ranL ranR
  refine ⟨?_, encode_size_public_status left right same keepL keepR ranL ranR⟩
  obtain ⟨items, source, scratch, out, io, bo, rs, a, rfl⟩ := encode_size_call left.1
  obtain ⟨items', source', scratch', out', io', bo', rs', b, rfl⟩ := encode_size_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, shape⟩ := same
  obtain ⟨_, exactL, runL, _, _, _, allowedL, timeL, _, _, _, _, _, strippedL, stackL, _⟩ :=
    encode_size_execution left.2.1 left.2.2.1 left.2.2.2.2 left.2.2.2.1 keepL
  obtain ⟨_, exactR, runR, _, _, _, _, timeR, _, _, _, _, _, strippedR, stackR, _⟩ :=
    encode_size_execution right.2.1 right.2.2.1 right.2.2.2.2 right.2.2.2.1 keepR
  have eventsL : tx = exactL := congrArg Prod.snd (Option.some.inj (ranL.symm.trans runL))
  have eventsR : ty = exactR := congrArg Prod.snd (Option.some.inj (ranR.symm.trans runR))
  rw [eventsL, eventsR]
  have sameStripped : exactL.map stripEvent = exactR.map stripEvent := by
    rw [strippedL, strippedR, encode_size_trace_model_public p items source scratch out io bo shape]
  have length : exactL.length = exactR.length := by
    simpa only [List.length_map] using congrArg List.length sameStripped
  have sameStack : exactL.map Event.sp = exactR.map Event.sp := by rw [stackL, stackR, length]
  exact linked_events_equal_from_core left.2.2.2.2.image right.2.2.2.2.image left.2.2.2.2.pc
    allowedL timeL timeR sameStack sameStripped

theorem rlp_encode_size.equal : Expected.rlp_encode_size :=
  ⟨encode_size_execution_field, encode_size_frame_field, encode_size_public_trace_field,
    encode_size_public_output_field⟩

#print axioms rlp_encode_size.equal

end Rlp.RISCV64
