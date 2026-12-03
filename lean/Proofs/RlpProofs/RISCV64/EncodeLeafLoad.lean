import RlpProofs.RISCV64.EncodeBodySites

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg)
open Rlp.Layout

private theorem one_test (n : Nat) (fits : n < 2^64) :
    (BitVec.ofNat 64 n = 1#64) ↔ n = 1 := by
  rw [← BitVec.toNat_inj]
  change n % (2^64) = 1 ↔ n = 1
  rw [Nat.mod_eq_of_lt fits]

theorem encode_leaf_load_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x6c#64) :
    ControlPath .encode base s (positionRows s encodeLeafLoad) (applySites s encodeLeafLoad) := by
  have linked : ∀ row ∈ encodeLeafLoad, Routine.encode.opAt row.1 = some row.2 := by
    intro row atLeaf
    apply encode_body_sites
    simp only [List.mem_append]
    tauto
  apply ControlPath.of_rows _ linked
  intro j bound
  change j < 4 at bound
  interval_cases j <;> simp only [encodeLeafLoad, List.take_succ_cons, List.take_zero,
    List.foldl_cons, List.foldl_nil, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem encode_leaf_load_effect (s : CPU) {count offset : Nat}
    (recordLength : WordAt s.mem.read8 (s.reg 13#5) 16 count)
    (recordOffset : WordAt s.mem.read8 (s.reg 13#5) 8 offset)
    (one : s.reg 6#5 = 1#64) :
    let out := applySites s encodeLeafLoad
    out.pc = s.pc + (if count = 1 then 0xa#64 else 0x1e#64) ∧
      out.reg 14#5 = BitVec.ofNat 64 count ∧
      out.reg 15#5 = s.reg 18#5 + BitVec.ofNat 64 offset ∧
      out.mem = s.mem := by
  have len := read_word_at recordLength
  have off := read_word_at recordOffset
  simp only [applySites, encodeLeafLoad, List.foldl_cons, List.foldl_nil, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases single : count = 1 <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, len, off, one,
      one_test count recordLength.1, single, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 offset)]
  all_goals simp [CPU.reg, CPU.put, CPU.advance]

#print axioms encode_leaf_load_control
#print axioms encode_leaf_load_effect

end Rlp.RISCV64
