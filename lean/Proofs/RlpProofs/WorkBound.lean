import RlpReference.Measure

namespace Rlp.Reference

/-- Number of iterations of all direct-child scans for records below index `n`. -/
def childIterations (rs : Array Record) : Nat → Nat
  | 0 => 0
  | n+1 => childIterations rs n + (childrenOf rs n).length

private theorem Partition.iterations {rs : Array Record} {first stop : Nat}
    (part : Partition rs first stop)
    (subtree : ∀ i, first ≤ i → i < stop → i < rs.size →
      childIterations rs (i+(recordAt rs i).items) + 1 =
        childIterations rs i + (recordAt rs i).items) :
    childIterations rs stop + (childIndices rs first stop).length =
      childIterations rs first + (stop-first) := by
  induction part with
  | done =>
    rw [childIndices, if_neg (Nat.lt_irrefl _)]
    simp
  | @next i stop inside positive rest ih =>
    have ordered := rest.ordered
    have current := subtree i (Nat.le_refl _) (by omega) inside
    have later := ih (fun j lower upper valid => subtree j (by omega) upper valid)
    rw [childIndices, if_pos (by omega), Nat.max_eq_right positive, List.length_cons]
    omega

private theorem subtree_iterations {rs : Array Record} {data : ByteArray} (wf : WellFormed rs data)
    (i : Nat) (inside : i < rs.size) :
    childIterations rs (i+(recordAt rs i).items) + 1 =
      childIterations rs i + (recordAt rs i).items := by
  obtain ⟨positive, fits, fields⟩ := wf.record i inside
  cases kind : (recordAt rs i).kind with
  | bytes =>
    simp only [kind] at fields
    have one := fields.1
    rw [one, childIterations, childrenOf, one, childIndices, if_neg (Nat.lt_irrefl _)]
    simp
  | list =>
    simp only [kind] at fields
    have forest := fields.iterations (fun j lower _ valid => subtree_iterations wf j valid)
    change childIterations rs (i+(recordAt rs i).items) + (childrenOf rs i).length =
      childIterations rs (i+1) + _ at forest
    rw [childIterations] at forest
    omega
termination_by rs.size - i
decreasing_by omega

/-- The reverse pass visits each non-root record once as a direct child, even
when the record table is deeply nested or several byte strings share data. -/
theorem total_child_iterations {rs : Array Record} {data : ByteArray} (wf : WellFormed rs data) :
    childIterations rs rs.size + 1 = rs.size := by
  have root := subtree_iterations wf 0 wf.nonempty
  simpa [wf.root, childIterations] using root

end Rlp.Reference
