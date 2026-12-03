import RlpProofs.RISCV64.MeasureEventModel

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr)
open Rlp.Layout Rlp.Reference

private theorem measure_loop_writes_root (items data scratch : Addr) {rs : Array Record} {payload : ByteArray}
    (n : Nat) (nonzero : 0 < n) (bound : n ≤ rs.size)
    (fits : ∀ j < n, subtreeLength rs payload j < wordLimit) :
    writeSite 0xbc (cellAt scratch 0) ∈ measureLoopEvents items data scratch rs payload n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have fit := fits n (by omega)
    simp only [measureLoopEvents, if_pos fit, List.mem_append]
    by_cases last : n = 0
    · subst n
      exact Or.inr (Or.inl (by simp [measureStoreEvents]))
    · exact Or.inr (Or.inr (ih (Nat.pos_of_ne_zero last) (by omega) (fun j hj => fits j (by omega))))

/-- A successful nested measurement has already written all eight bytes of the
root length when the wrapper next reads that word. -/
theorem measure_call_writes_root (items data scratch : Crypto.Baseline.Region) (ioff doff : Nat)
    {rs : Array Record} {payload : ByteArray} (wf : WellFormed rs payload)
    {expected : Array Nat} (result : rlp_measure rs payload scratch.bytes = .ok expected) :
    writeSite 0xbc (scratch.base + 8#64) ∈ measureCallEvents items data scratch ioff doff rs payload := by
  have enough : scratchSize rs.size ≤ scratch.bytes := by
    by_contra no
    have tooShort := measure_short rs payload scratch.bytes (by omega)
    rw [tooShort] at result
    cases result
  have rootFit : subtreeLength rs payload 0 < wordLimit := by
    by_contra overflow
    have formula : rlp_measure rs payload scratch.bytes =
        if wordLimit ≤ subtreeLength rs payload 0 then .error .lengthOverflow else .ok (lengths rs payload) :=
      measure_sufficient _ _ _ enough
    rw [formula, if_pos (Nat.le_of_not_gt overflow)] at result
    cases result
  have slots : ∀ j < rs.size, subtreeLength rs payload j < wordLimit :=
    fun j inside => Nat.lt_of_le_of_lt (subtree_le_root wf j inside) rootFit
  have actualRoot := measure_loop_writes_root
    (items.base + BitVec.ofNat 64 ioff) (data.base + BitVec.ofNat 64 doff) scratch.base rs.size
      wf.nonempty (Nat.le_refl _) slots
  simp only [measureCallEvents, if_neg (Nat.not_lt_of_ge enough), List.mem_append]
  exact Or.inr (Or.inl (Or.inr (by simpa [cellAt] using actualRoot)))

#print axioms measure_call_writes_root

end Rlp.RISCV64
