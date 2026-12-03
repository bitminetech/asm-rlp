import RlpReference.Tree

namespace Rlp.Reference

def childSum (rs : Array Record) (data : ByteArray) (cursor stop : Nat) : Nat :=
  ((childIndices rs cursor stop).map (subtreeLength rs data)).sum

theorem childSum_done (rs : Array Record) (data : ByteArray) (stop : Nat) :
    childSum rs data stop stop = 0 := by rw [childSum, childIndices, if_neg (by omega)]; rfl

theorem childSum_next {rs : Array Record} (data : ByteArray) {cursor stop : Nat}
    (more : cursor < stop) (positive : 0 < (recordAt rs cursor).items) :
    childSum rs data cursor stop = subtreeLength rs data cursor +
      childSum rs data (cursor+(recordAt rs cursor).items) stop := by
  unfold childSum
  rw [childIndices, if_pos more, Nat.max_eq_right positive]
  rfl

/-- The machine accumulates the children before the cursor. Its word addition
is exact provided the complete parent subtree fits. -/
theorem child_add_fits {rs : Array Record} (data : ByteArray) {cursor stop acc total : Nat}
    (more : cursor < stop) (positive : 0 < (recordAt rs cursor).items)
    (remaining : acc + childSum rs data cursor stop = total) (fits : total < wordLimit) :
    acc + subtreeLength rs data cursor < wordLimit ∧
      (acc + subtreeLength rs data cursor) +
        childSum rs data (cursor + (recordAt rs cursor).items) stop = total := by
  rw [childSum_next data more positive] at remaining
  omega

theorem list_subtree_length {rs : Array Record} {data : ByteArray} {i : Nat}
    (inside : i < rs.size) (kind : (recordAt rs i).kind = .list) :
    let payload := childSum rs data (i+1) (i+(recordAt rs i).items)
    subtreeLength rs data i = prefixSize payload + payload := by
  rw [subtreeLength_eq _ _ _ inside]
  simp only [recordLength, kind, childrenOf, childSum]

theorem leaf_subtree_length {rs : Array Record} {data : ByteArray} {i : Nat}
    (inside : i < rs.size) (kind : (recordAt rs i).kind = .bytes) :
    subtreeLength rs data i = leafLength data (recordAt rs i).offset (recordAt rs i).length := by
  rw [subtreeLength_eq _ _ _ inside]
  simp [recordLength, kind]

end Rlp.Reference
