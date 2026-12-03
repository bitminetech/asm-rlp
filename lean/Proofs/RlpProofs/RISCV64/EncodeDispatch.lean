import RlpProofs.RISCV64.EncodeSelect
import RlpProofs.RISCV64.EncodeRegisterFrame

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem encode_record_select_one (s : CPU) :
    (applySites s encodeRecordSelect).reg 6#5 = 1#64 := by
  simp [applySites, encodeRecordSelect, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance]
  split <;> simp

theorem encode_record_guard_terminal (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x58#64)
    (last : s.reg 12#5 = s.reg 11#5) :
    let out := encodeRecordGuard.step s
    ControlPath .encode base s [(s,encodeRecordGuard)] out ∧
      out.pc = Routine.encode.address base + 0x13c#64 ∧ out.mem = s.mem ∧
      (∀ r : Reg, out.reg r = s.reg r) := by
  have test : (s.reg 12#5).ult (s.reg 11#5) = false := by
    rw [last, BitVec.ult_eq_decide]
    simp
  have execution := encode_record_guard_done s test
  refine ⟨.cons pc encode_record_select_sites.1 (.nil _), ?_, ?_, ?_⟩
  · rw [execution]
    change s.pc + 228#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  · rw [execution]
  · intro r
    rw [execution]
    simp only [CPU.reg]

#print axioms encode_record_select_one
#print axioms encode_record_guard_terminal

end Rlp.RISCV64
