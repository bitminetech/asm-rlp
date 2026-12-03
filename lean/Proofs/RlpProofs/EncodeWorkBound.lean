import RlpReference.Measure

namespace Rlp.Reference

/-- Payload copied by one record visit. Lists emit only their own header. -/
def recordCopyBytes (row : Record) : Nat :=
  if row.kind = .bytes then row.length else 0

private theorem copy_bytes_fold (rows : List Record) (initial : Nat) :
    rows.foldl (fun count row => if row.kind = .bytes then count + row.length else count) initial =
      initial + (rows.map recordCopyBytes).sum := by
  induction rows generalizing initial with
  | nil => simp
  | cons row rows ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    unfold recordCopyBytes
    split <;> omega

/-- Per-record fixed and copy costs sum exactly over a forward table suffix. -/
theorem encode_cost_suffix (records : Array Record) (fixed perByte : Nat)
    {first count : Nat} (bounds : first + count = records.size) :
    ((List.range' first count).map (fun index =>
      fixed + perByte * recordCopyBytes (recordAt records index))).sum =
      fixed * count + perByte * ((records.toList.drop first).map recordCopyBytes).sum := by
  induction count generalizing first with
  | zero =>
    have late : records.toList.length ≤ first := by simpa using Nat.le_of_eq bounds.symm
    rw [List.range'_zero, List.drop_eq_nil_of_le late]
    simp
  | succ count ih =>
    have inRange : first < records.size := by omega
    have listRange : first < records.toList.length := by simpa using inRange
    have row : records.toList[first] = recordAt records first := by
      rw [Array.getElem_toList, recordAt, Array.getElem?_eq_getElem inRange]
      rfl
    rw [List.range'_succ, List.map_cons, List.sum_cons,
      ih (first := first+1) (by omega), List.drop_eq_getElem_cons listRange,
      List.map_cons, List.sum_cons, row, Nat.mul_succ, Nat.mul_add]
    omega

private theorem sum_map_le (xs : List Nat) (a b : Nat → Nat)
    (le : ∀ i ∈ xs, a i ≤ b i) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    exact Nat.add_le_add (le _ List.mem_cons_self)
      (ih (fun i member => le i (List.mem_cons_of_mem _ member)))

/-- Bound the native loop from instruction counts for each record and each
copied payload byte. The payload sum is the one used by the portable ABI. -/
theorem encode_cost_bound (records : Array Record) (cost : Nat → Nat) (fixed perByte : Nat)
    (each : ∀ i, i < records.size → cost i ≤ fixed + perByte * recordCopyBytes (recordAt records i)) :
    ((List.range' 0 records.size).map cost).sum ≤
      fixed * records.size +
        perByte * (records.foldl (fun count row => if row.kind = .bytes then count + row.length else count) 0) := by
  have expanded := encode_cost_suffix records fixed perByte (first := 0) (count := records.size) (by simp)
  rw [List.drop_zero] at expanded
  rw [← Array.foldl_toList, copy_bytes_fold, Nat.zero_add, ← expanded]
  apply sum_map_le
  intro i member
  exact each i (by simpa only [List.mem_range'_1, Nat.zero_add, Nat.zero_le, true_and] using member)

end Rlp.Reference
