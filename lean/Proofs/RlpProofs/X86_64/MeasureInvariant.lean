import RlpProofs.X86_64.MeasureStore
import RlpReference.Measure

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference Crypto.Baseline

/-- The reverse measure loop has already written the reference lengths for
every record at or beyond the cursor. -/
def MeasuredSuffix (mem : Mem) (scratch : Region) (expected : Array Nat) (cursor : Nat) : Prop :=
  ∀ index : Fin expected.size, cursor ≤ index.val →
    WordAt mem.read scratch.base (8 + 8 * index.val) expected[index.val]

/-- Storing the newly measured record updates its slot, leaves all previously
measured slots intact, and extends the suffix by one. -/
theorem measuredSuffix_store {mem : Mem} {scratch : Region} {expected : Array Nat}
    {cursor : Nat} (index : cursor < expected.size)
    (sizeWord : scratch.bytes < 2 ^ 64) (enough : scratchSize expected.size ≤ scratch.bytes)
    (width : expected[cursor] < 2 ^ 64)
    (already : MeasuredSuffix mem scratch expected (cursor + 1)) :
    MeasuredSuffix
      (mem.writeSize .q (scratch.base + BitVec.ofNat 64 (8 + 8 * cursor)) (BitVec.ofNat 64 expected[cursor]))
      scratch expected cursor := by
  intro record measured
  by_cases current : record.val = cursor
  · have same : record = ⟨cursor, index⟩ := Fin.ext current
    subst record
    exact write_word_at _ _ _ _ width
  · have later : cursor + 1 ≤ record.val := by omega
    obtain ⟨oldWidth, oldWord⟩ := already record later
    refine ⟨oldWidth, fun lane => ?_⟩
    change (mem.writeN (scratch.base + BitVec.ofNat 64 (8 + 8 * cursor))
      (BitVec.ofNat 64 expected[cursor]) 8).read
      (scratch.base + BitVec.ofNat 64 (8 + 8 * record.val + lane.val)) = _
    rw [writeN_frame _]
    · exact oldWord lane
    · intro j stored equality
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at equality
      have lhs : 8 + 8 * cursor + j < 2 ^ 64 := by
        unfold scratchSize at enough
        omega
      have rhs : 8 + 8 * record.val + lane.val < 2 ^ 64 := by
        have laneBound := lane.isLt
        have recordBound := record.isLt
        unfold scratchSize at enough
        omega
      have eq := congrArg BitVec.toNat equality
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lhs, Nat.mod_eq_of_lt rhs] at eq
      have laneBound := lane.isLt
      omega

theorem measuredSuffix_finished {mem : Mem} {scratch : Region} {expected : Array Nat}
    (sized : Sized mem.read scratch) (enough : scratchSize expected.size ≤ scratch.bytes)
    (finished : MeasuredSuffix mem scratch expected 0) :
    LengthsAt mem.read scratch expected :=
  ⟨sized, enough, fun i => finished i (Nat.zero_le _)⟩

end Rlp.X86_64
