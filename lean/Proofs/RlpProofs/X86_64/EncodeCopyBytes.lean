import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86

private theorem readN_lane_bit (mem : Mem) :
    ∀ (size : Nat) (base : Val) (lane bit : Nat),
      lane < size → size ≤ 8 → bit < 8 →
      (mem.readN base size).getLsbD (8 * lane + bit) =
        (mem.read (base + BitVec.ofNat 64 lane)).getLsbD bit := by
  intro size
  induction size with
  | zero => intro base lane bit impossible; omega
  | succ size ih =>
    intro base lane bit inside width bitBound
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases lane with
    | zero =>
      simp [bitBound, show bit < 64 by omega]
    | succ lane =>
      have high : 8 ≤ 8 * (lane + 1) + bit := by omega
      have low : 8 * (lane + 1) + bit < 64 := by omega
      have idx : 8 * (lane + 1) + bit - 8 = 8 * lane + bit := by omega
      have firstByte : (mem.read base).getLsbD (8 * (lane + 1) + bit) = false :=
        BitVec.getLsbD_of_ge _ _ high
      simp only [low, high, decide_true, Bool.true_and, firstByte, Bool.and_false, Bool.or_false, idx]
      rw [ih _ _ _ (by omega) (by omega) bitBound]
      have outside : ¬ 8 * (lane + 1) + bit < 8 := by omega
      have addr : base + 1#64 + BitVec.ofNat 64 lane = base + BitVec.ofNat 64 (lane + 1) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
        exact congrArg (base + ·) (BitVec.add_comm (1 : Val) (BitVec.ofNat 64 lane))
      simp [outside, addr]

theorem readN_byte_lane (mem : Mem) (base : Val) {size lane : Nat}
    (inside : lane < size) (width : size ≤ 8) :
    ((mem.readN base size >>> (8 * lane)).setWidth 8) =
      mem.read (base + BitVec.ofNat 64 lane) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit idx
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simpa [idx] using readN_lane_bit mem size base lane bit inside width idx

theorem copy_word_lane (mem : Mem) (source dest : Val) {lane : Nat} (inside : lane < 8) :
    ((mem.writeSize .q dest (mem.readSize .q source)).read (dest + BitVec.ofNat 64 lane)) =
      mem.read (source + BitVec.ofNat 64 lane) := by
  change (mem.writeN dest (mem.readN source 8) 8).read (dest + BitVec.ofNat 64 lane) = _
  rw [writeN_in _ _ _ _ _ inside (by decide)]
  exact readN_byte_lane mem source inside (by decide)

theorem copy_one_lane (mem : Mem) (source dest : Val) :
    (mem.writeSize .b dest ((mem.read source).zeroExtend 64)).read dest = mem.read source := by
  change (mem.writeN dest ((mem.read source).zeroExtend 64) 1).read dest = _
  change (mem.write dest (((mem.read source).zeroExtend 64).setWidth 8)).read dest = _
  rw [Mem.read_write_same]
  simp

end Rlp.X86_64
