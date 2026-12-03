import RlpProofs.RISCV64.Arithmetic
import RlpReference.Measure

namespace Rlp.RISCV64

open Rlp.Reference

/-- The item extent bounds the count tightly enough that the prelude's
    shift-and-add capacity calculation is exact in an RV64 word. -/
theorem measure_scratch_word {offset count extent : Nat}
    (header : 24 ≤ offset) (fits : offset + 32 * count ≤ extent) (word : extent < wordLimit) :
    (BitVec.ofNat 64 count <<< 3) + 8#64 = BitVec.ofNat 64 (scratchSize count) ∧
      scratchSize count < wordLimit := by
  change extent < 2^64 at word
  have total : 8 + 8 * count < 2^64 := by omega
  refine ⟨?_, total⟩
  apply BitVec.eq_of_toNat_eq
  simp only [scratchSize, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (show count < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show count * 8 < 18446744073709551616 by omega)]
  congr 1
  omega

#print axioms measure_scratch_word

end Rlp.RISCV64
