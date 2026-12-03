import RlpProofs.RISCV64.EncodeDigitsValue

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)

def EncodeDigitStream.runUnit (stream : EncodeDigitStream) (s : CPU) : CPU :=
  applySites s stream.sites

theorem EncodeDigitStream.control (stream : EncodeDigitStream) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 stream.offset) :
    ControlPath .encode base s (positionRows s stream.sites) (stream.runUnit s) := by
  apply ControlPath.of_rows stream.sites stream.linked
  intro i bound
  change i < 5 at bound
  interval_cases i <;> cases stream <;>
    simp only [EncodeDigitStream.sites, EncodeDigitStream.offset, EncodeDigitStream.valueRegister,
      EncodeDigitStream.shiftRegister, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, pc, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

private theorem digit_sites_length (stream : EncodeDigitStream) : stream.sites.length = 5 := by
  cases stream <;> rfl

private theorem run_unit_as (stream : EncodeDigitStream) (s : CPU) :
    stream.runUnit s = (stream.sites[4]'(by rw [digit_sites_length] <;> decide)).2.step
      (digitPrefixCPU s stream.valueRegister stream.shiftRegister) := rfl

private theorem shift_is_last (digit : Nat) (bound : digit < 8) :
    (BitVec.ofNat 64 (8*digit) = 0#64) ↔ digit = 0 := by
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    change (8*digit) % (2^64) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega : 8*digit < 2^64)] at h
    omega
  · rintro rfl
    rfl

private theorem digit_branch_pc (stream : EncodeDigitStream) (s : CPU) :
    ((stream.sites[4]'(by rw [digit_sites_length] <;> decide)).2.step s).pc = s.pc +
      (if s.reg stream.shiftRegister = 0#64 then 4#64 else -12#64) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases stream <;>
    simp [EncodeDigitStream.sites, EncodeDigitStream.offset, EncodeDigitStream.valueRegister,
      EncodeDigitStream.shiftRegister, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Crypto.RISCV64.Branch.taken, zero, CPU.advance] <;> split <;> simp_all

private theorem digit_branch_regs_mem (stream : EncodeDigitStream) (s : CPU) :
    ((stream.sites[4]'(by rw [digit_sites_length] <;> decide)).2.step s).regs = s.regs ∧ ((stream.sites[4]'(by rw [digit_sites_length] <;> decide)).2.step s).mem = s.mem := by
  cases stream <;>
    simp [EncodeDigitStream.sites, EncodeDigitStream.offset, EncodeDigitStream.valueRegister,
      EncodeDigitStream.shiftRegister, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] <;>
    split <;> trivial

theorem EncodeDigitStream.unit_effect (stream : EncodeDigitStream) (s : CPU) {value digit : Nat}
    (valueFits : value < 2^64) (digitFits : digit < 8)
    (input : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (amount : s.reg stream.shiftRegister = BitVec.ofNat 64 (8 * (digit + 1))) :
    let out := stream.runUnit s
    out.pc = s.pc + (if digit = 0 then 16#64 else 0#64) ∧
      out.reg stream.shiftRegister = BitVec.ofNat 64 (8 * digit) ∧
      out.reg stream.valueRegister = s.reg stream.valueRegister ∧
      out.reg 10#5 = s.reg 10#5 + 1#64 ∧
      out.mem = s.mem.write8 (s.reg 10#5) (BitVec.ofNat 8 (value / 256^digit)) := by
  let next := digitPrefixCPU s stream.valueRegister stream.shiftRegister
  have nextPC : next.pc = s.pc + 12#64 := digitPrefixCPU_pc s _ _
  obtain ⟨nextShift, nextValue, nextDest, nextMem⟩ := digitPrefixCPU_effect s
    (by cases stream <;> decide) (by cases stream <;> decide) (by cases stream <;> decide)
    (by cases stream <;> decide) (by cases stream <;> decide) (by cases stream <;> decide)
    digitFits valueFits input amount
  dsimp only
  rw [run_unit_as]
  change ((stream.sites[4]'(by rw [digit_sites_length] <;> decide)).2.step next).pc = _ ∧ _ ∧ _ ∧ _ ∧ _
  have fixed := digit_branch_regs_mem stream next
  have kept (r : Reg) : ((stream.sites[4]'(by rw [digit_sites_length] <;> decide)).2.step next).reg r = next.reg r := by
    simp only [CPU.reg, fixed.1]
  refine ⟨?_, (kept _).trans nextShift, (kept _).trans nextValue, (kept _).trans nextDest, fixed.2.trans nextMem⟩
  rw [digit_branch_pc, nextPC, nextShift, BitVec.add_assoc]
  simp only [shift_is_last digit digitFits]
  split <;> simp

#print axioms EncodeDigitStream.control
#print axioms EncodeDigitStream.unit_effect

end Rlp.RISCV64
