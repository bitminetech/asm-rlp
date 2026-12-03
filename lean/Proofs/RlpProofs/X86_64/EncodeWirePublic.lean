import RlpProofs.X86_64.EncodeForwardState
import RlpProofs.PublicSizing

namespace Rlp.X86_64

open Rlp.Layout Rlp.Reference

/-- Each output pointer of a fitting encode is determined by the public
record structure and the one-byte singleton classes. -/
theorem wirePiece_size_public {records : Array Record} {bytes other : ByteArray}
    (shape : SameEncodingShape records bytes other) (left : WellFormed records bytes)
    (right : WellFormed records other) (fits : subtreeLength records bytes 0 < wordLimit)
    {i : Nat} (inside : i < records.size) :
    (wirePiece records bytes i).size = (wirePiece records other i).size := by
  have publicLength (i : Nat) : subtreeLength records bytes i = subtreeLength records other i := by
    unfold subtreeLength
    rw [public_lengths shape]
  have a : subtreeLength records bytes i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root left i inside) fits
  have b : subtreeLength records other i < wordLimit := (publicLength i) ▸ a
  cases kind : (recordAt records i).kind with
  | list =>
    have h := wirePiece_list inside kind a
    have h' := wirePiece_list inside kind b
    dsimp only at h h'
    rw [h, h', publicLength i]
  | bytes =>
    have row := left.record i inside
    dsimp only at row
    simp only [kind] at row
    have aa := (encode_subtree_span left i inside a).2
    have bb := (encode_subtree_span right i inside b).2
    rw [row.2.2.1] at aa bb
    simp only [wireSpan, ByteArray.append_empty] at aa bb
    exact aa.trans ((publicLength i).trans bb.symm)

theorem encodedLength_public {records : Array Record} {bytes other : ByteArray}
    (shape : SameEncodingShape records bytes other) (left : WellFormed records bytes)
    (right : WellFormed records other) (fits : subtreeLength records bytes 0 < wordLimit)
    {n : Nat} (inside : n ≤ records.size) :
    encodedLength records bytes n = encodedLength records other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [encodedLength_next, encodedLength_next, ih (by omega), wirePiece_size_public shape left right fits (by omega)]

theorem leaf_singleton_public {records : Array Record} {left right : ByteArray}
    (shape : SameEncodingShape records left right) (leftWF : WellFormed records left)
    (rightWF : WellFormed records right) {i : Nat} (inside : i < records.size)
    (kind : (recordAt records i).kind = .bytes) :
    let r := recordAt records i
    EthLib.Serialization.Rlp.isSingleLowByte (left.extract r.offset (r.offset+r.length)) =
      EthLib.Serialization.Rlp.isSingleLowByte (right.extract r.offset (r.offset+r.length)) := by
  let r := recordAt records i
  have a := leftWF.record i inside
  have b := rightWF.record i inside
  dsimp only at a b
  simp only [kind] at a b
  have lhs : r.offset+r.length ≤ left.size := a.2.2.2
  have rhs : r.offset+r.length ≤ right.size := b.2.2.2
  have leftSize := leaf_slice_size lhs
  have rightSize := leaf_slice_size rhs
  have mem : r ∈ records := by
    simpa [r, recordAt, Array.getElem?_eq_getElem inside] using Array.getElem_mem (xs := records) inside
  change EthLib.Serialization.Rlp.isSingleLowByte (left.extract r.offset (r.offset+r.length)) =
    EthLib.Serialization.Rlp.isSingleLowByte (right.extract r.offset (r.offset+r.length))
  by_cases one : r.length = 1
  · have l : (left.extract r.offset (r.offset+r.length)).size = 1 := leftSize.trans one
    have v : (right.extract r.offset (r.offset+r.length)).size = 1 := rightSize.trans one
    unfold EthLib.Serialization.Rlp.isSingleLowByte
    rw [dif_pos l, dif_pos v]
    simp only [ByteArray.getElem_extract, Nat.add_zero]
    have pub := shape.2 r mem kind one
    rw [getElem!_pos left _ (by omega), getElem!_pos right _ (by omega)] at pub
    by_cases below : left[r.offset]'(by omega) < 0x80
    · simp [below, pub.mp below]
    · have above : ¬ right[r.offset]'(by omega) < 0x80 := fun h => below (pub.mpr h)
      simp [below, above]
  · simp [EthLib.Serialization.Rlp.isSingleLowByte, leftSize, rightSize, one]

end Rlp.X86_64
