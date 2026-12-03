import RlpProofs.RISCV64.EncodeBodySites

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Rlp.Layout

private theorem slot_offset (base : Addr) (index : Nat) :
    (BitVec.ofNat 64 index <<< 3) + base = base + BitVec.ofNat 64 (8 * index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 8 + base = _
  rw [BitVec.add_comm _ base, ← BitVec.ofNat_mul, Nat.mul_comm index]

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem encode_list_load_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xde#64) :
    ControlPath .encode base s (positionRows s encodeListLoad) (applySites s encodeListLoad) := by
  have linked : ∀ row ∈ encodeListLoad, Routine.encode.opAt row.1 = some row.2 := by
    have checked : encodeListLoad.all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  apply ControlPath.of_rows _ linked
  intro j bound
  change j < 5 at bound
  interval_cases j <;> simp only [encodeListLoad, List.take_succ_cons, List.take_zero, List.foldl_cons,
    List.foldl_nil, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
    Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

theorem encode_list_load_effect (s : CPU) {i total : Nat}
    (index : s.reg 12#5 = BitVec.ofNat 64 i)
    (length : WordAt s.mem.read8 (s.reg 19#5) (8 * i) total) :
    let out := applySites s encodeListLoad
    out.pc = s.pc + (if total ≤ 56 then 18#64 else 30#64) ∧
      out.reg 14#5 = BitVec.ofNat 64 total ∧ out.mem = s.mem := by
  have payload := read_word_at length
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  have test : (56#64).ult (BitVec.ofNat 64 total) = decide (56 < total) := by
    rw [BitVec.ult_eq_decide]
    change decide (56 < total % (2^64)) = _
    rw [Nat.mod_eq_of_lt (show total < 2^64 from length.1)]
  simp only [applySites, encodeListLoad, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases short : total ≤ 56
  · have notLong : ¬56 < total := by omega
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, zero, index, slot_offset,
      payload, test, short, notLong, BitVec.add_assoc]
    all_goals simp [CPU.advance, CPU.reg, CPU.put]
  · have long : 56 < total := by omega
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, zero, index, slot_offset,
      payload, test, short, long, BitVec.add_assoc]
    all_goals simp [CPU.advance, CPU.reg, CPU.put]

#print axioms encode_list_load_control
#print axioms encode_list_load_effect

end Rlp.RISCV64
