import EthLib.Base.Proofs.ByteOrder

namespace Rlp.RISCV64

open EthLib.Base.ByteOrder

private theorem length_le_iff (value width : Nat) :
    byteLength value ≤ width ↔ value < 256^width := by
  constructor
  · intro fits
    exact Nat.lt_of_lt_of_le (lt_byteLength value) (Nat.pow_le_pow_right (by decide) fits)
  · exact byteLength_le_of_lt

/-- Shifting a positive unsigned length right by eight removes exactly one
significant byte, including the final iteration that reaches zero. -/
theorem byte_length_after_division (value : Nat) (nonzero : value ≠ 0) :
    byteLength (value / 256) + 1 = byteLength value := by
  have next_iff (width : Nat) : byteLength (value / 256) ≤ width ↔ byteLength value ≤ width + 1 := by
    rw [length_le_iff, length_le_iff, Nat.div_lt_iff_lt_mul (by decide : 0 < 256), Nat.pow_succ]
  have positive : 0 < byteLength value := byteLength_pos nonzero
  have count : byteLength (value / 256) ≤ byteLength value - 1 :=
    (next_iff (byteLength value - 1)).mpr (by omega)
  have complete : byteLength value ≤ byteLength (value / 256) + 1 :=
    (next_iff (byteLength (value / 256))).mp (Nat.le_refl _)
  omega

theorem eight_bit_shift (value : Nat) (fits : value < 2^64) :
    BitVec.ofNat 64 value >>> (8 : Nat) = BitVec.ofNat 64 (value / 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
    Nat.shiftRight_eq_div_pow, show (2^8 : Nat) = 256 from rfl]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits)]

theorem length_shift_test (value width : Nat) (valueFits : value < 2^64) (widthFits : width < 8) :
    ((BitVec.ofNat 64 value) >>> ((BitVec.ofNat 64 (8*width)).setWidth 6).toNat = 0#64) ↔
      value < 256^width := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt valueFits, Nat.mod_eq_of_lt (by omega : 8*width < 2^64),
    Nat.mod_eq_of_lt (by omega : 8*width < 2^6), Nat.zero_mod, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul, show (2^8 : Nat) = 256 from rfl]
  have positive : 0 < (256 : Nat)^width := Nat.pow_pos (by decide)
  simp [Nat.div_eq_zero_iff, Nat.ne_of_gt positive]

#print axioms byte_length_after_division
#print axioms length_shift_test

end Rlp.RISCV64
