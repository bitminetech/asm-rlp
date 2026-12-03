import RlpProofs.RISCV64.EncodeRecordLayout
import RlpProofs.PublicSizing

namespace Rlp.RISCV64

open Rlp.Reference Rlp.Layout

theorem encode_public_piece_size {rs : Array Record} {left right : ByteArray}
    (wfL : WellFormed rs left) (wfR : WellFormed rs right)
    (shape : SameEncodingShape rs left right) {i : Nat} (inside : i < rs.size)
    (fits : subtreeLength rs left i < wordLimit) :
    (wirePiece rs left i).size = (wirePiece rs right i).size := by
  have sameLength (j : Nat) : subtreeLength rs left j = subtreeLength rs right j := by
    simp only [subtreeLength,public_lengths shape]
  cases kind : (recordAt rs i).kind with
  | bytes =>
    have single : (recordAt rs i).items = 1 := by
      have h := (wfL.record i inside).2.2
      rw [kind] at h
      exact h.1
    have leftLen := (encode_subtree_span wfL i inside fits).2
    have rightLen := (encode_subtree_span wfR i inside (sameLength i ▸ fits)).2
    simp only [single,wireSpan,ByteArray.append_empty] at leftLen rightLen
    exact leftLen.trans ((sameLength i).trans rightLen.symm)
  | list =>
    have lhs := (encode_wire_list (data := left) inside kind).2
    have rhs := (encode_wire_list (data := right) inside kind).2
    have sameSum : ((childrenOf rs i).map (subtreeLength rs left)).sum =
        ((childrenOf rs i).map (subtreeLength rs right)).sum := by
      have sameFn : subtreeLength rs left = subtreeLength rs right := funext sameLength
      rw [sameFn]
    rw [lhs,rhs,sameSum]

theorem encode_public_prefix_size {rs : Array Record} {left right : ByteArray}
    (wfL : WellFormed rs left) (wfR : WellFormed rs right)
    (shape : SameEncodingShape rs left right) {start count : Nat} (inside : start + count ≤ rs.size)
    (fits : ∀ i < rs.size, subtreeLength rs left i < wordLimit) :
    (wireSpan (wirePiece rs left) start count).size = (wireSpan (wirePiece rs right) start count).size := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [wireSpan,wireSpan,ByteArray.size_append,ByteArray.size_append,
      encode_public_piece_size wfL wfR shape (by omega) (fits start (by omega)),ih (by omega)]

#print axioms encode_public_prefix_size

end Rlp.RISCV64
