import RlpReference.Tree

namespace Rlp.Reference
open EthLib.Serialization.Rlp

/-- Completed adjacent subtrees in a pre-order record table. The item list is
reversed to match the accumulator in the upstream strict decoder. -/
inductive DecodedForest (input : ByteArray) (rs : Array Record) : Nat → Nat → List Item → Prop where
  | empty (i : Nat) : DecodedForest input rs i i []
  | bytes {first i off len items} (prior : DecodedForest input rs first i items)
      (record : rs[i]? = some ⟨.bytes,off,len,1⟩) (within : off+len ≤ input.size) :
      DecodedForest input rs first (i+1) (.bytes (input.extract off (off+len)) :: items)
  | list {first i stop off len items contents} (prior : DecodedForest input rs first i items)
      (record : rs[i]? = some ⟨.list,off,len,stop-i⟩) (within : off+len ≤ input.size)
      (children : DecodedForest input rs (i+1) stop contents) :
      DecodedForest input rs first stop (.list contents.reverse :: items)

namespace DecodedForest

theorem ordered (f : DecodedForest input rs first stop items) : first ≤ stop := by
  induction f <;> omega

theorem transport {rs table : Array Record} (f : DecodedForest input rs first stop items)
    (same : ∀ i, first ≤ i → i < stop → table[i]? = rs[i]?) :
    DecodedForest input table first stop items := by
  induction f with
  | empty => exact .empty _
  | bytes prior record within ih =>
    have := prior.ordered
    exact .bytes (ih fun j lo hi => same j lo (by omega)) ((same _ (by omega) (by omega)).trans record) within
  | list prior record within children ihp ihc =>
    have := prior.ordered
    have := children.ordered
    exact .list (ihp fun j lo hi => same j lo (by omega)) ((same _ (by omega) (by omega)).trans record)
      within (ihc fun j lo hi => same j (by omega) hi)

private theorem record_facts {rs : Array Record} {i : Nat} {r : Record} (h : rs[i]? = some r) :
    i < rs.size ∧ recordAt rs i = r := by
  refine ⟨?_, by simp [recordAt, h]⟩
  by_cases inside : i < rs.size
  · exact inside
  · simp [Array.getElem?_eq_none (by omega : rs.size ≤ i)] at h

private theorem extend_partition {rs : Array Record} {first i : Nat} (p : Partition rs first i)
    (inside : i < rs.size) (positive : 0 < (recordAt rs i).items) :
    Partition rs first (i+(recordAt rs i).items) := by
  induction p with
  | done => exact .next inside positive (.done _)
  | next valid pos remaining ih => exact .next valid pos (ih inside positive)

theorem partition (f : DecodedForest input rs first stop items) : Partition rs first stop := by
  induction f with
  | empty => exact .done _
  | bytes prior record within ih =>
    obtain ⟨inside, eq⟩ := record_facts record
    simpa [eq] using extend_partition ih inside (by simp [eq])
  | @list first i stop off len items contents prior record within children ihp ihc =>
    obtain ⟨inside, eq⟩ := record_facts record
    have ordered := children.ordered
    have step := extend_partition ihp inside (by simp [eq]; omega)
    simpa only [eq, show i+(stop-i) = stop by omega] using step

theorem fields (f : DecodedForest input rs first stop items) (j : Nat)
    (lo : first ≤ j) (hi : j < stop) :
    let r := recordAt rs j
    0 < r.items ∧ j+r.items ≤ stop ∧
      match r.kind with
      | .bytes => r.items = 1 ∧ r.offset+r.length ≤ input.size
      | .list => Partition rs (j+1) (j+r.items) := by
  induction f with
  | empty => omega
  | @bytes first i off len items prior record within ih =>
    by_cases last : i = j
    · subst j
      simp [(record_facts record).2, within]
    · obtain ⟨positive, endBound, content⟩ := ih lo (by omega)
      exact ⟨positive, by omega, content⟩
  | @list first i stop off len items contents prior record within children ihp ihc =>
    have ordered := children.ordered
    by_cases earlier : j < i
    · obtain ⟨positive, endBound, content⟩ := ihp lo earlier
      exact ⟨positive, by omega, content⟩
    by_cases root : i = j
    · subst j
      have finish : i+(stop-i) = stop := by omega
      simp [(record_facts record).2, finish, children.partition]
      omega
    · exact ihc (by omega) hi

private theorem extend_indices {rs : Array Record} {first i : Nat} (p : Partition rs first i)
    (positive : 0 < (recordAt rs i).items) :
    childIndices rs first (i+(recordAt rs i).items) = childIndices rs first i ++ [i] := by
  induction p with
  | done i =>
    rw [childIndices, if_pos (by omega), Nat.max_eq_right positive, childIndices,
      if_neg (Nat.lt_irrefl _), childIndices, if_neg (Nat.lt_irrefl _)]
    rfl
  | @next first i inside pos rest ih =>
    have bound := rest.ordered
    rw [childIndices, if_pos (by omega), Nat.max_eq_right pos]
    rw [show childIndices rs first i = first :: childIndices rs (first+(recordAt rs first).items) i by
      rw [childIndices, if_pos (by omega), Nat.max_eq_right pos]]
    simp [ih positive]

theorem values (f : DecodedForest input rs first stop items) :
    (childIndices rs first stop).map (itemAt rs input) = items.reverse := by
  induction f with
  | empty => rw [childIndices, if_neg (Nat.lt_irrefl _)]; rfl
  | @bytes first i off len items prior record within ih =>
    obtain ⟨inside, eq⟩ := record_facts record
    have extension := extend_indices prior.partition (by simp [eq])
    simp only [eq] at extension
    have leaf : itemAt rs input i = .bytes (input.extract off (off+len)) := by
      rw [itemAt, dif_pos inside]; simp [eq]
    simp [extension, ih, leaf]
  | @list first i stop off len items contents prior record within children ihp ihc =>
    obtain ⟨inside, eq⟩ := record_facts record
    have ordered := children.ordered
    have finish : i+(stop-i) = stop := by omega
    have extension := extend_indices prior.partition (by simp [eq]; omega)
    simp only [eq, finish] at extension
    have value : itemAt rs input i = .list contents.reverse := by
      rw [itemAt, dif_pos inside]
      simp [eq, childrenOf, finish, ← ihc]
    simp [extension, ihp, value]

end DecodedForest
end Rlp.Reference
