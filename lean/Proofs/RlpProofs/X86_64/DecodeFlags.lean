import RlpProofs.X86_64.DecodeWord
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64
open X86

theorem decode_cmp_b (sz : Size) (a b : Val) (f : Flags) :
    Cc.b.eval (Flags.sub sz a b f) = decide (Value.trunc sz a < Value.trunc sz b) := rfl

private theorem decode_trunc_nat (sz : Size) (v : Val) :
    (Value.trunc sz v).toNat = v.toNat % (2 ^ sz.bits) := by
  have mask : (Size.mask sz).toNat = 2^sz.bits-1 := by cases sz <;> rfl
  simp only [Value.trunc,BitVec.toNat_and,mask,Nat.and_two_pow_sub_one_eq_mod]

theorem decode_cmp_e (sz : Size) (a b : Val) (f : Flags) :
    Cc.e.eval (Flags.sub sz a b f) = decide (Value.trunc sz a = Value.trunc sz b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc_trunc,beq_iff_eq,decide_eq_true_eq]
  have trunc_eq (x y : Val) : Value.trunc sz x = Value.trunc sz y ↔ x.setWidth sz.bits = y.setWidth sz.bits := by
    simp only [←BitVec.toNat_inj,decode_trunc_nat,BitVec.toNat_setWidth]
  have size : sz.bits ≤ 64 := by cases sz <;> decide
  have zero : Value.trunc sz 0 = 0 := by simp [Value.trunc]
  rw [←zero,trunc_eq,trunc_eq,BitVec.sub_eq_add_neg,BitVec.setWidth_add _ _ size,BitVec.setWidth_neg_of_le size]
  have widthZero : (0 : Val).setWidth sz.bits = 0 := by apply BitVec.eq_of_toNat_eq; simp
  simp only [widthZero,←BitVec.sub_eq_add_neg]
  have zeroBits : 0#sz.bits = (0 : BitVec sz.bits) := by cases sz <;> rfl
  rw [←zeroBits]
  constructor
  · intro h
    simpa only [BitVec.sub_add_cancel,BitVec.zero_add] using congrArg (·+b.setWidth sz.bits) h
  · intro h
    rw [h,BitVec.sub_self]

theorem decode_cmp_ne (sz : Size) (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub sz a b f) = decide (Value.trunc sz a ≠ Value.trunc sz b) := by
  change (!(Cc.e.eval _)) = _
  rw [decode_cmp_e]
  simp

theorem decode_cmp_ae (sz : Size) (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub sz a b f) = decide (Value.trunc sz b ≤ Value.trunc sz a) := by
  change (!(Cc.b.eval _)) = _
  rw [decode_cmp_b]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def,BitVec.le_def]

theorem decode_cmp_a (sz : Size) (a b : Val) (f : Flags) :
    Cc.a.eval (Flags.sub sz a b f) = decide (Value.trunc sz b < Value.trunc sz a) := by
  change (!(Cc.b.eval _) && !(Cc.e.eval _)) = _
  rw [decode_cmp_b,decode_cmp_e]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def,←BitVec.toNat_inj]
  omega

theorem decode_test_e (a : Val) (bit : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q a bit f) = decide (a = 0) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Bool.beq_eq_decide_eq]

theorem decode_test_ne (a : Val) (bit : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q a bit f) = decide (a ≠ 0) := by
  change (!(Cc.e.eval _)) = _
  rw [decode_test_e]
  simp

end Rlp.X86_64
