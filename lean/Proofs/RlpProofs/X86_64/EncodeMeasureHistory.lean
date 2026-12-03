import RlpProofs.X86_64.EncodeSizeHistory
import RlpProofs.X86_64.EncodeRefusal

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private theorem measuredSlot_in_reverse_shape (base items data scratch stack : Val)
    {records : Array Record} {bytes : ByteArray} (wf : WellFormed records bytes)
    (fits : subtreeLength records bytes 0 < wordLimit) {count index : Nat}
    (inside : index < count) (bound : count ≤ records.size) :
    ∀ a ∈ initializedWord (scratch + BitVec.ofNat 64 (8*index)),
      a ∈ traceWrites (measureReverseShape base items data scratch stack records bytes count) := by
  induction count with
  | zero => omega
  | succ last ih =>
    rw [measureReverseShape]
    have fitting : subtreeLength records bytes last < wordLimit :=
      Nat.lt_of_le_of_lt (subtree_le_root wf last (by omega)) fits
    rw [if_neg (Nat.not_le.mpr fitting)]
    intro a member
    rw [traceWrites_append]
    apply List.mem_append_right
    rw [traceWrites_append]
    by_cases lastEq : index = last
    · subst index
      apply List.mem_append_left
      simpa [traceWrites, measureStoreShape, traceMark, Event.public, initializedWord, Access.addresses] using member
    · exact List.mem_append_right _ (ih (by omega) (by omega) a member)

/-- A successful actual measurement has initialized every slot used by
the native forward writer. -/
theorem encode_measured_slots_written (base items data scratch stack : Val)
    (itemOffset dataOffset capacity : Nat) {records : Array Record} {bytes : ByteArray}
    {sizes : Array Nat} (wf : WellFormed records bytes)
    (success : rlp_measure records bytes capacity = .ok sizes)
    {index : Nat} (inside : index < records.size) :
    ∀ a ∈ initializedWord (scratch + BitVec.ofNat 64 (8+8*index)),
      a ∈ traceWrites (measureCallShape base items data scratch stack itemOffset dataOffset capacity records bytes) := by
  obtain ⟨enough, rfl⟩ := successful_measure_sizes success
  have fits : subtreeLength records bytes 0 < wordLimit := by
    by_cases overflow : wordLimit ≤ subtreeLength records bytes 0
    · have tooBig : wordLimit ≤ (lengths records bytes)[0]?.getD 0 := overflow
      rw [measure_sufficient records bytes capacity enough, if_pos tooBig] at success
      contradiction
    · exact Nat.lt_of_not_ge overflow
  intro a read
  rw [measureCallShape, if_neg (Nat.not_lt.mpr enough), traceWrites_append]
  apply List.mem_append_right
  apply List.mem_append_right
  apply measuredSlot_in_reverse_shape base _ _ _ _ wf fits inside (Nat.le_refl _) a
  change a ∈ initializedWord (scratch + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8*index))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

end Rlp.X86_64
