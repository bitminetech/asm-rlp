import RlpProofs.ARM64.Fetch

namespace Rlp.ARM64

/-- ARM64's carry flag from ADDS is exactly overflow of the unsigned sum. -/
theorem unsigned_add_carry (x y : BitVec 64) :
    (Arm64.AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  have hx := x.isLt
  have hy := y.isLt
  have bound : x.toNat + y.toNat < 2 ^ 65 := by omega
  have sum : ((y.setWidth 65) + (x.setWidth 65)).toNat = x.toNat + y.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
    rw [Nat.add_comm, Nat.mod_eq_of_lt bound]
  change (0#65 + ((y.setWidth 65) + (x.setWidth 65))).msb = _
  rw [BitVec.zero_add, BitVec.msb_eq_decide, sum]

theorem unsigned_add_result (x y : BitVec 64) :
    (Arm64.AddWithCarry64 x y false).1 = x + y := by
  simp [Arm64.AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]

private theorem leadingLoop {width : Nat} {x : BitVec width} {highest : Nat}
    (bit : x.getLsbD highest = true)
    (higher : ∀ i, highest < i → x.getLsbD i = false)
    (limit : Nat) (includes : highest < limit) :
    Arm64.countLeadingZeros.loop x limit = width - 1 - highest := by
  induction limit with
  | zero => omega
  | succ limit ih =>
    by_cases last : highest = limit
    · subst limit
      simp [Arm64.countLeadingZeros.loop, bit]
    · have prior : highest < limit := by omega
      simp [Arm64.countLeadingZeros.loop, higher limit prior, ih prior]

theorem leadingZeros_eq_log2 (x : BitVec 64) (nonzero : x.toNat ≠ 0) :
    Arm64.countLeadingZeros x = 63 - x.toNat.log2 := by
  unfold Arm64.countLeadingZeros
  apply leadingLoop
  · exact Nat.testBit_log2 nonzero
  · intro i hi
    have below := (Nat.log2_lt nonzero).mp hi
    change x.toNat.testBit i = false
    cases found : x.toNat.testBit i
    · rfl
    · have ge := Nat.ge_two_pow_of_testBit found
      omega
  · exact (Nat.log2_lt nonzero).mpr x.isLt

/-- The register arithmetic performed by the HEADER_SIZE macro. -/
def headerArithmetic (length : BitVec 64) : BitVec 64 :=
  if length.toNat < 56 then 1
  else ((71#64 - BitVec.ofNat 64 (Arm64.countLeadingZeros length)) >>> 3) + 1

theorem headerArithmetic_size (length : BitVec 64) :
    (headerArithmetic length).toNat = if length.toNat < 56 then 1 else 2 + length.toNat.log2 / 8 := by
  unfold headerArithmetic
  split
  · rfl
  next long =>
    have nonzero : length.toNat ≠ 0 := by omega
    have logBound := (Nat.log2_lt nonzero).mpr length.isLt
    let zeros := BitVec.ofNat 64 (Arm64.countLeadingZeros length)
    have zerosNat : zeros.toNat = 63 - length.toNat.log2 := by
      simp only [zeros, leadingZeros_eq_log2 length nonzero, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have zerosBound : zeros ≤ 71#64 := by
      rw [BitVec.le_def, zerosNat]
      change 63 - length.toNat.log2 ≤ 71
      omega
    have sub : (71#64 - zeros).toNat = 71 - (63 - length.toNat.log2) := by
      rw [BitVec.toNat_sub_of_le zerosBound, zerosNat]
      rfl
    have shifted : ((71#64 - zeros) >>> 3).toNat = (71 - (63 - length.toNat.log2)) / 8 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, sub]
    change (((71#64 - zeros) >>> 3) + 1#64).toNat = _
    rw [BitVec.toNat_add_of_lt (by rw [shifted]; change _ + 1 < 2 ^ 64; omega), shifted]
    change _ + 1 = _
    omega

end Rlp.ARM64
