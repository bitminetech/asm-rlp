import RlpProofs.RISCV64.EncodeBodySites

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem encode_singleton_check_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x76#64) :
    ControlPath .encode base s (positionRows s encodeSingletonCheck)
      (applySites s encodeSingletonCheck) := by
  have linked : ∀ row ∈ encodeSingletonCheck, Routine.encode.opAt row.1 = some row.2 := by
    have checked : encodeSingletonCheck.all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  apply ControlPath.of_rows _ linked
  intro j bound
  change j < 3 at bound
  interval_cases j <;> simp only [encodeSingletonCheck, List.take_succ_cons, List.take_zero,
    List.foldl_cons, List.foldl_nil, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

private theorem byte_unsigned_test (b : BitVec 8) : (b.setWidth 64).ult 128#64 = decide (b.toNat < 128) := by
  rw [BitVec.ult_eq_decide]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have needed : b.toNat < 2^64 := by have bounded := b.isLt; omega
  simp only [Nat.mod_eq_of_lt needed, Nat.reduceMod]

theorem encode_singleton_check_effect (s : CPU) (b : BitVec 8)
    (read : s.mem.read8 (s.reg 15#5) = b) :
    let out := applySites s encodeSingletonCheck
    out.pc = s.pc + (if b.toNat < 128 then 12#64 else 20#64) ∧
      out.reg 5#5 = b.setWidth 64 ∧ out.mem = s.mem := by
  simp only [applySites, encodeSingletonCheck, List.foldl_cons, List.foldl_nil, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases low : b.toNat < 128 <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, read, byte_unsigned_test,
      low, BitVec.add_assoc]
  all_goals simp [CPU.advance, CPU.reg, CPU.put]

theorem encode_singleton_emit_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x82#64) :
    ControlPath .encode base s (positionRows s encodeSingletonEmit)
      (applySites s encodeSingletonEmit) := by
  have linked : ∀ row ∈ encodeSingletonEmit, Routine.encode.opAt row.1 = some row.2 := by
    have checked : encodeSingletonEmit.all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  apply ControlPath.of_rows _ linked
  intro j bound
  change j < 3 at bound
  interval_cases j <;> simp only [encodeSingletonEmit, List.take_succ_cons, List.take_zero,
    List.foldl_cons, List.foldl_nil, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_write,
    Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

theorem encode_singleton_emit_effect (s : CPU) (b : BitVec 8) (data : s.reg 5#5 = b.setWidth 64) :
    let out := applySites s encodeSingletonEmit
    out.pc = s.pc + 0xb6#64 ∧ out.reg 10#5 = s.reg 10#5 + 1#64 ∧
      out.mem = s.mem.write8 (s.reg 10#5) b := by
  have low : (b.setWidth 64).setWidth 8 = b := by
    apply BitVec.eq_of_toNat_eq
    have small : b.toNat < 2^8 := b.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2^64)]
  simp [applySites, encodeSingletonEmit, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.store, data, low, BitVec.add_assoc]
  all_goals simp [CPU.advance, CPU.reg, CPU.put]

#print axioms encode_singleton_check_control
#print axioms encode_singleton_check_effect
#print axioms encode_singleton_emit_control
#print axioms encode_singleton_emit_effect

end Rlp.RISCV64
