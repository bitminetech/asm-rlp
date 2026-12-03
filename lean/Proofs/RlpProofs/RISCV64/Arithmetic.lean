import RlpReference.Types
import RlpModels.RISCV64.Instructions

namespace Rlp.RISCV64

open Rlp.Reference (prefixSize wordLimit)

theorem add_wraps_iff (x y : BitVec 64) :
    (x + y).toNat < y.toNat ↔ wordLimit ≤ x.toNat + y.toNat := by
  unfold wordLimit
  rw [BitVec.toNat_add]
  have xBound := x.isLt
  have yBound := y.isLt
  by_cases wrapped : 2^64 ≤ x.toNat + y.toNat
  · rw [Nat.mod_eq_sub_mod wrapped, Nat.mod_eq_of_lt (by omega : x.toNat + y.toNat - 2^64 < 2^64)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x.toNat + y.toNat < 2^64)]
    omega

theorem add_value_of_no_wrap (x y : BitVec 64) (fits : x.toNat + y.toNat < wordLimit) :
    (x + y).toNat = x.toNat + y.toNat := by
  change x.toNat + y.toNat < 2^64 at fits
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]

theorem header_shifts (word : BitVec 64) (long : 56 ≤ word.toNat) :
    let count := 1 + word.toNat.log2 / 8
    count ≤ 8 ∧ prefixSize word.toNat = 1 + count ∧
      (∀ n < count, (word >>> (8 * n)).toNat ≠ 0) ∧
      (word >>> (8 * count)).toNat = 0 := by
  dsimp only
  have positive : word.toNat ≠ 0 := by omega
  have logarithmBound : word.toNat.log2 < 64 := (Nat.log2_lt positive).mpr word.isLt
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp [prefixSize, show ¬ word.toNat < 56 by omega]
    omega
  · intro n earlier
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have low : 8 * n ≤ word.toNat.log2 := by omega
    have powLow := (Nat.le_log2 positive).mp low
    have q := (Nat.le_div_iff_mul_le (by positivity : 0 < (2 : Nat) ^ (8 * n))).mpr
      (show 1 * 2 ^ (8 * n) ≤ word.toNat by simpa using powLow)
    omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ((Nat.log2_lt positive).mp (by omega))

#print axioms add_wraps_iff
#print axioms header_shifts

end Rlp.RISCV64
