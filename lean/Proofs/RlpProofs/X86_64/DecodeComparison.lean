import RlpProofs.X86_64.DecodeRelation

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit MeasureEventSite)

abbrev DecodeTransfer := List Val × List Val

def DecodeMark.transfers (m : DecodeMark) : List DecodeTransfer :=
  m.accesses.map fun a =>
    match a.kind with
    | .read => (RISCV64.addressSpan a.address a.length, [])
    | .write => ([], RISCV64.addressSpan a.address a.length)
    | .fetch => ([], [])

def decodeSiteTransfers (s : RISCV64.MeasureEventSite) : List DecodeTransfer :=
  if s.reads.isEmpty && s.writes.isEmpty then [] else [(s.reads,s.writes)]

theorem decode_read_transfer (n : Nat) (a : Val) (w : Nat) (pos : 0 < w) :
    decodeSiteTransfers (RISCV64.readSite n a w) = [(RISCV64.addressSpan a w, [])] := by
  cases w with
  | zero => omega
  | succ w => simp [decodeSiteTransfers,RISCV64.readSite,RISCV64.addressSpan]

theorem decode_write_transfer (n : Nat) (a : Val) :
    decodeSiteTransfers (RISCV64.writeSite n a) = [([], RISCV64.addressSpan a 8)] := rfl

theorem decode_put_digit (v : Val) (b : BitVec 8) :
    Value.writeView .b (v <<< 8) (b.zeroExtend 64) = (v <<< 8) ||| (b.zeroExtend 64) := by
  change ((v <<< (8 : Nat)) &&& ((BitVec.allOnes 64) <<< (8 : Nat))) |||
    (b.setWidth 64 &&& (BitVec.allOnes 8).setWidth 64) = _
  rw [BitVec.and_comm (v <<< (8 : Nat)), BitVec.allOnes_shiftLeft_and_shiftLeft,
    ← BitVec.setWidth_and, BitVec.and_allOnes]

theorem decode_sub_width (a b : Val) : a - 1#64 - b = a - b + (-1#64) := by
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg]
  ac_rfl

theorem decode_leading_width (a b : Val) : a + 1#64 + b = a + b + 1#64 := by ac_rfl

@[simp] theorem decode_trunc_d_1 : Value.trunc .d 1#64 = 1#64 := rfl
@[simp] theorem decode_trunc_d_2 : Value.trunc .d 2#64 = 2#64 := rfl
@[simp] theorem decode_trunc_d_128 : Value.trunc .d 128#64 = 128#64 := rfl
@[simp] theorem decode_trunc_d_183 : Value.trunc .d 183#64 = 183#64 := rfl
@[simp] theorem decode_trunc_d_191 : Value.trunc .d 191#64 = 191#64 := rfl
@[simp] theorem decode_trunc_d_247 : Value.trunc .d 247#64 = 247#64 := rfl
@[simp] theorem decode_trunc_b_zero : Value.trunc .b 0#64 = 0#64 := rfl

theorem decode_rv_eq (a b : Val) : Crypto.RISCV64.Branch.taken .eq a b = decide (a = b) := by
  simp [Crypto.RISCV64.Branch.taken,Bool.beq_eq_decide_eq]
theorem decode_rv_ne (a b : Val) : Crypto.RISCV64.Branch.taken .ne a b = decide (a ≠ b) := by
  simp [Crypto.RISCV64.Branch.taken,Bool.beq_eq_decide_eq,bne]
theorem decode_rv_lt (a b : Val) : Crypto.RISCV64.Branch.taken .ltu a b = decide (a < b) := rfl
theorem decode_rv_ge (a b : Val) : Crypto.RISCV64.Branch.taken .geu a b = decide (b ≤ a) := by
  apply Bool.eq_iff_iff.mpr
  simp [Crypto.RISCV64.Branch.taken,BitVec.ult,BitVec.le_def]
theorem decode_extent_eq {m n : Val} (ok : m ≤ n) : (!decide (m<n)) = decide (m=n) := by
  by_cases same : m = n
  · subst n; simp
  · have lt : m < n := Nat.lt_of_le_of_ne (show m.toNat ≤ n.toNat from ok)
      (fun equal => same (BitVec.eq_of_toNat_eq equal))
    simp [same,lt]

theorem decode_carry_above (s : Cpu) : Cc.ae.eval s.flags = !s.flags.cf := rfl

/-- Correspondence between two independently checked straight-line block
    summaries. The observations compare the ordered reads and writes at
    byte granularity. Instruction fetch addresses stay architecture-specific. -/
structure DecodeStepCommon (p : DecodePart) (s : Cpu) (t : Crypto.RISCV64.CPU) : Prop where
  memory : decodeBytes (decoderEffect p s).mem = (p.summary t).memory
  transfers : (decoderEffect p s).events.flatMap DecodeMark.transfers = (p.summary t).sites.flatMap decodeSiteTransfers
  registers : DecodeFixed (fun r => decodeRegValue s r (decoderEffect p s).changed)
    (fun r => RISCV64.decodeRegister t r (p.summary t).changed)

def DecodeStepTo (p : DecodePart) (q : DecodePoint) (base : Val) (s : Cpu) (t : Crypto.RISCV64.CPU) : Prop :=
  (decoderEffect p s).next = base + BitVec.ofNat 64 q.x86Offset ∧
  (p.summary t).next = BitVec.ofNat 64 q.rvOffset ∧
  ∀ cf, (∀ b, (decoderEffect p s).below = some b → cf = b) →
    decodeLive (fun r => decodeRegValue s r (decoderEffect p s).changed)
      (fun r => RISCV64.decodeRegister t r (p.summary t).changed) cf q

def DecodeSimulates (p : DecodePart) : Prop :=
  ∀ base s t, DecodeRelated (.part p) base s t →
    DecodeStepCommon p s t ∧ ∃ q, DecodeStepTo p q base s t

end Rlp.X86_64
