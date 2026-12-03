import RlpProofs.X86_64.EncodePublicOutput
import RlpProofs.X86_64.EncodeWirePublic
import RlpProofs.X86_64.MeasureTracePublic

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference Rlp.Baseline

private theorem encode_record_shape_public
    {records : Array Record} {bytes other : ByteArray}
    (shape : SameEncodingShape records bytes other) (left : WellFormed records bytes)
    (right : WellFormed records other) (base table input scratch dest : Val) {i : Nat}
    (inside : i < records.size) :
    encodeRecordShape base table input scratch dest records bytes i =
      encodeRecordShape base table input scratch dest records other i := by
  unfold encodeRecordShape
  dsimp only
  by_cases kind : (recordAt records i).kind = .bytes
  · rw [if_pos kind, if_pos kind]
    unfold encodeLeafPieceShape
    rw [leaf_singleton_public shape left right inside kind]
  · rw [if_neg kind, if_neg kind]
    have same : subtreeLength records bytes i = subtreeLength records other i := by
      simp only [subtreeLength, public_lengths shape]
    rw [same]

private theorem forward_shape_public
    {records : Array Record} {bytes other : ByteArray}
    (shape : SameEncodingShape records bytes other) (left : WellFormed records bytes)
    (right : WellFormed records other) (fits : subtreeLength records bytes 0 < wordLimit)
    (code output : Region) (table input scratch : Val) {i n : Nat}
    (inside : i+n ≤ records.size) :
    forwardShape code output table input scratch records bytes i n =
      forwardShape code output table input scratch records other i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have next : i < records.size := by omega
    have length := encodedLength_public shape left right fits (Nat.le_of_lt next)
    simp only [forwardShape, forwardStepShape, length, ih (by omega : i+1+n ≤ records.size)]
    rw [encode_record_shape_public shape left right _ _ _ _ _ next]

private theorem encode_shape_public {code stack output : Region} {items data scratch : Val}
    {iOff dOff scratchSpace : Nat} {records : Array Record} {bytes other : ByteArray}
    (shape : SameEncodingShape records bytes other) (left : WellFormed records bytes)
    (right : WellFormed records other) :
    encodeLinkedTrace code stack output items data scratch iOff dOff scratchSpace records bytes =
      encodeLinkedTrace code stack output items data scratch iOff dOff scratchSpace records other := by
  unfold encodeLinkedTrace
  dsimp only
  rw [measure_call_shape_public _ _ _ _ _ _ _ _ shape]
  unfold encodeSuffixTrace
  have lengths : subtreeLength records bytes 0 = subtreeLength records other 0 := by
    simp only [subtreeLength, public_lengths shape]
  rw [public_measure shape]
  cases result : rlp_measure records other scratchSpace with
  | error e => rfl
  | ok ns =>
    dsimp only
    rw [← lengths]
    split
    · rfl
    · rename_i fits
      have rootFits : subtreeLength records bytes 0 < wordLimit := by omega
      unfold encodeUpperSuccessTrace encodeWriteTrace encodeForwardTrace
      rw [forward_shape_public shape left right rootFits _ _ _ _ _ (Nat.zero_add _ ▸ Nat.le_refl records.size)]

/-- Equality of actual public x86 encoder events under any two allowed
schedules. The one-byte classes are public, with payload content left arbitrary. -/
theorem encode_public_trace_field :
    ∀ c d p a s u ex ey, Entry target .encode c p a s → Entry target .encode d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
      target.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d place authority before otherState ex ey left right same leftSchedule rightSchedule x tx y ty runX runY
  have status := encode_public_status left right same leftSchedule rightSchedule runX runY
  obtain ⟨items, data, scratch, output, iOff, dOff, records, bytes, rfl⟩ := encode_call_cases left.1
  obtain ⟨items', data', scratch', output', iOff', dOff', records', other, rfl⟩ := encode_call_cases right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨a, eventsA, _, runA, _, _, _, _, _, _, _, _, rawA, _⟩ := encode_scheduled left leftSchedule
  obtain ⟨b, eventsB, _, runB, _, _, _, _, _, _, _, _, rawB, _⟩ := encode_scheduled right rightSchedule
  have txEq : tx = eventsA := congrArg Prod.snd (Option.some.inj (runX.symm.trans runA))
  have tyEq : ty = eventsB := congrArg Prod.snd (Option.some.inj (runY.symm.trans runB))
  refine ⟨?_, status⟩
  rw [txEq, tyEq, rawA, rawB]
  exact congrArg (List.map Event.public) (encode_shape_public shape left.2.1.1.2.2.1 right.2.1.1.2.2.1)

end Rlp.X86_64
