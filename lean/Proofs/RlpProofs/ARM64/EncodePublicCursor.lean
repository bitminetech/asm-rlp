import RlpProofs.EncodeStream
import RlpProofs.PublicSizing

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference

private theorem measurePublic {rs : Array Record} {left right : ByteArray}
    (same : SameEncodingShape rs left right) : subtreeLength rs left = subtreeLength rs right := by
  funext i
  simp only [subtreeLength, public_lengths same]

/-- The native output increment per row depends only on the public record
shape, though the byte values written by a leaf can differ. -/
theorem encode_piece_size_public {rs : Array Record} {left right : ByteArray}
    (same : SameEncodingShape rs left right)
    (leftValid : WellFormed rs left) (rightValid : WellFormed rs right)
    (root : subtreeLength rs left 0 < wordLimit) (i : Nat) (inside : i < rs.size) :
    (wirePiece rs left i).size = (wirePiece rs right i).size := by
  have totals := measurePublic same
  cases kind : (recordAt rs i).kind with
  | list =>
    simp only [wirePiece, kind, totals]
  | bytes =>
    have fields := (leftValid.record i inside).2.2
    rw [kind] at fields
    have rowCount : (recordAt rs i).items = 1 := fields.1
    have fits := Nat.lt_of_le_of_lt (subtree_le_root leftValid i inside) root
    have fitsRight : subtreeLength rs right i < wordLimit := totals ▸ fits
    have a := (encode_subtree_span leftValid i inside fits).2
    have b := (encode_subtree_span rightValid i inside fitsRight).2
    simp only [rowCount, wireSpan, ByteArray.append_empty] at a b
    exact a.trans ((congrFun totals i).trans b.symm)

/-- All prefix cursors at record entries agree across calls with the same
public output length and encoding shape. -/
theorem encode_cursor_public {rs : Array Record} {left right : ByteArray}
    (same : SameEncodingShape rs left right)
    (leftValid : WellFormed rs left) (rightValid : WellFormed rs right)
    (root : subtreeLength rs left 0 < wordLimit) {n : Nat} (bounded : n ≤ rs.size) :
    (wireSpan (wirePiece rs left) 0 n).size = (wireSpan (wirePiece rs right) 0 n).size := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wireSpan_next, wireSpan_next, ByteArray.size_append, ByteArray.size_append, Nat.zero_add, Nat.zero_add,
      ih (by omega), encode_piece_size_public same leftValid rightValid root n (by omega)]

end Rlp.ARM64
