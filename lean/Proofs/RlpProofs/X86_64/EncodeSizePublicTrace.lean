import RlpProofs.X86_64.EncodeSizeScheduled
import RlpProofs.X86_64.MeasureTracePublic

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem encode_size_trace_public (base sp items data scratch output : Val)
    (itemOffset dataOffset capacity : Nat) {records : Array Record} {a b : ByteArray}
    (shape : SameEncodingShape records a b) :
    encodeSizeTrace base sp items data scratch output itemOffset dataOffset capacity records a =
      encodeSizeTrace base sp items data scratch output itemOffset dataOffset capacity records b := by
  unfold encodeSizeTrace
  rw [measure_call_shape_public base items data scratch (sp - 32) itemOffset dataOffset capacity shape]
  unfold encodeSizeContinuationTrace
  rw [public_measure shape capacity]

theorem encode_size_public_trace_field :
    ∀ c d p a s u ex ey, Entry target .encodeSize c p a s → Entry target .encodeSize d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
    target.run p a ey d.instructionBound u = some (y, ty) →
    tx = ty ∧ target.status x = target.status y := by
  intro c d p authority s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  obtain ⟨items, data, scratch, output, io, doff, records, bytes, rfl⟩ := encode_size_call_cases left.1
  obtain ⟨items', data', scratch', output', io', doff', records', other, rfl⟩ :=
    encode_size_call_cases right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨a, ts, _, actualA, _, _, _, resultA, _, _, _, traceA, _⟩ :=
    encode_size_scheduled left keepLeft
  obtain ⟨b, tu, _, actualB, _, _, _, resultB, _, _, _, traceB, _⟩ :=
    encode_size_scheduled right keepRight
  have eqA := Option.some.inj (actualA.symm.trans runX)
  have eqB := Option.some.inj (actualB.symm.trans runY)
  have rs : a = x := congrArg Prod.fst eqA
  have ru : b = y := congrArg Prod.fst eqB
  have es : ts = tx := congrArg Prod.snd eqA
  have eu : tu = ty := congrArg Prod.snd eqB
  subst x
  subst y
  subst tx
  subst ty
  constructor
  · rw [traceA, traceB, encode_size_stack_pointer left, encode_size_stack_pointer right]
    exact congrArg (List.map Event.public)
      (encode_size_trace_public p.code.base (p.stack.base + 32) items.base data.base scratch.base
        output.base io doff scratch.bytes shape)
  · have eq : rlp_encode_size records bytes scratch.bytes = rlp_encode_size records other scratch.bytes := by
      unfold rlp_encode_size
      rw [public_measure shape scratch.bytes]
    simp only [Call.resultAt] at resultA resultB
    rw [eq] at resultA
    cases hr : rlp_encode_size records other scratch.bytes with
    | error e =>
      rw [hr] at resultA resultB
      exact resultA.trans resultB.symm
    | ok n =>
      rw [hr] at resultA resultB
      exact resultA.1.trans resultB.1.symm

end Rlp.X86_64
