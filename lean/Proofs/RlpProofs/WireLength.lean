import RlpReference.Decode

namespace Rlp.Reference
open EthLib.Serialization.Rlp

/-- Accumulate one length byte with the word operations used by the three
decoders. -/
def lengthByteStep (acc : BitVec 64) (b : UInt8) : BitVec 64 :=
  (acc <<< 8) ||| b.toBitVec.zeroExtend 64

theorem lengthByteStep_exact (acc : Nat) (b : UInt8) :
    lengthByteStep (BitVec.ofNat 64 acc) b = BitVec.ofNat 64 (256*acc + b.toNat) := by
  have combine := Nat.two_pow_add_eq_or_of_lt (i := 8) b.toBitVec.isLt acc
  change 256*acc+b.toNat = (256*acc ||| b.toNat) at combine
  rw [combine, BitVec.ofNat_or]
  unfold lengthByteStep
  congr 1
  · rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.mul_comm]
    rfl
  · apply BitVec.eq_of_toNat_eq
    have bound : b.toNat < 2^64 := Nat.lt_trans b.toBitVec.isLt (by decide)
    simp only [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound]
    rfl

def readLengthWord (input : ByteArray) (pos count : Nat) (acc : BitVec 64)
    (bound : pos+count ≤ input.size) : BitVec 64 :=
  match count with
  | 0 => acc
  | k+1 => readLengthWord input (pos+1) k (lengthByteStep acc (input[pos]'(by omega))) (by omega)

theorem readLengthWord_exact (input : ByteArray) (pos count acc : Nat) (bound : pos+count ≤ input.size) :
    readLengthWord input pos count (BitVec.ofNat 64 acc) bound =
      BitVec.ofNat 64 (readBigEndian input pos count acc bound) := by
  induction count generalizing pos acc with
  | zero => rfl
  | succ k ih =>
    rw [readLengthWord,readBigEndian,lengthByteStep_exact,ih]

private theorem readBigEndian_bound (input : ByteArray) (pos k acc : Nat) (bound : pos+k ≤ input.size) :
    readBigEndian input pos k acc bound < (acc+1)*256^k := by
  induction k generalizing pos acc with
  | zero => simp [readBigEndian]
  | succ k ih =>
    rw [readBigEndian]
    have estimate := ih (pos+1) (256*acc+input[pos].toNat) (by omega)
    have digit : input[pos].toNat < 256 := input[pos].toBitVec.isLt
    have step : 256*acc + input[pos].toNat + 1 ≤ (acc+1)*256 := by omega
    have scale := Nat.mul_le_mul_right (256^k) step
    exact Nat.lt_of_lt_of_le estimate (by simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scale)

/-- Every RLP long-form length occupies 1–8 bytes. For this entire range
the scalar word loop reproduces the upstream natural number without wrap. -/
theorem readLengthWord_toNat (input : ByteArray) (pos width : Nat)
    (bound : pos+width ≤ input.size) (widthLimit : width ≤ 8) :
    (readLengthWord input pos width 0 bound).toNat = readBigEndian input pos width 0 bound := by
  rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 by rfl,readLengthWord_exact,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have result := readBigEndian_bound input pos width 0 bound
  have powBound : 256^width ≤ 256^8 := Nat.pow_le_pow_right (by decide) widthLimit
  change 256^width ≤ 2^64 at powBound
  simp at result
  omega

end Rlp.Reference
