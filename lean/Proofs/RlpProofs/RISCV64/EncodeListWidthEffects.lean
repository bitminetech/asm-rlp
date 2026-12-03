import RlpProofs.RISCV64.EncodeListWidthSites

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)

private theorem width_eq_eight (guess : Nat) (fits : guess ≤ 8) :
    (BitVec.ofNat 64 guess = 8#64) ↔ guess = 8 := by
  rw [← BitVec.toNat_inj]
  change guess % (2^64) = 8 ↔ guess = 8
  rw [Nat.mod_eq_of_lt (by omega : guess < 2^64)]

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem encode_list_candidate_effect (s : CPU) {total guess : Nat}
    (guessFits : guess ≤ 8) (enough : guess + 1 ≤ total)
    (input : s.reg 14#5 = BitVec.ofNat 64 total)
    (width : s.reg 7#5 = BitVec.ofNat 64 guess) :
    let out := applySites s encodeListWidthCandidate
    out.pc = s.pc + (if guess = 8 then 28#64 else 12#64) ∧
      out.reg 28#5 = BitVec.ofNat 64 (total-1-guess) ∧
      out.reg 7#5 = s.reg 7#5 ∧ out.reg 14#5 = s.reg 14#5 ∧ out.mem = s.mem := by
  have sub : BitVec.ofNat 64 total - BitVec.ofNat 64 guess + (-1#64) =
      BitVec.ofNat 64 (total-1-guess) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega), ← BitVec.sub_eq_add_neg]
    change BitVec.ofNat 64 (total-guess) - BitVec.ofNat 64 1 = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    congr 1
    omega
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [applySites, encodeListWidthCandidate, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  have raw14 : s.regs[14] = BitVec.ofNat 64 total := by simpa [CPU.reg] using input
  have raw7 : s.regs[7] = BitVec.ofNat 64 guess := by simpa [CPU.reg] using width
  have sub' : BitVec.ofNat 64 total - BitVec.ofNat 64 guess + 18446744073709551615#64 =
      BitVec.ofNat 64 (total-1-guess) := sub
  by_cases stop : guess = 8
  · subst guess
    simp [Crypto.RISCV64.Branch.taken, input, width, BitVec.add_assoc]
    all_goals simp [CPU.advance, CPU.reg, CPU.put, sub', raw7, raw14, BitVec.add_assoc]
  · have notEight : BitVec.ofNat 64 guess ≠ 8#64 :=
      fun h => stop ((width_eq_eight _ guessFits).mp h)
    simp [Crypto.RISCV64.Branch.taken, input, width, stop, BitVec.add_assoc]
    all_goals simp [CPU.advance, CPU.reg, CPU.put, notEight, sub', raw7, raw14, BitVec.add_assoc]

theorem encode_list_test_effect (s : CPU) {candidate guess : Nat}
    (guessSmall : guess < 8) (candidateFits : candidate < 2^64)
    (input : s.reg 28#5 = BitVec.ofNat 64 candidate) (width : s.reg 7#5 = BitVec.ofNat 64 guess) :
    let out := applySites s encodeListWidthTest
    out.pc = s.pc + (if candidate < 256^guess then 16#64 else 12#64) ∧
      out.reg 28#5 = s.reg 28#5 ∧ out.reg 7#5 = s.reg 7#5 ∧
      out.reg 14#5 = s.reg 14#5 ∧ out.mem = s.mem := by
  have shifted : BitVec.ofNat 64 guess <<< 3 = BitVec.ofNat 64 (8*guess) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 guess * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm guess]
  have test := length_shift_test candidate guess candidateFits guessSmall
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [applySites, encodeListWidthTest, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  have raw28 : s.regs[28] = BitVec.ofNat 64 candidate := by simpa [CPU.reg] using input
  have raw7 : s.regs[7] = BitVec.ofNat 64 guess := by simpa [CPU.reg] using width
  have test' : (BitVec.ofNat 64 candidate >>> (8 * guess % 64) = 0#64) ↔
      candidate < 256^guess := by simpa using test
  by_cases complete : candidate < 256^guess
  · have eq := test'.mpr complete
    simp [Crypto.RISCV64.Branch.taken, input, width, shifted, complete, BitVec.add_assoc]
    all_goals simp [CPU.advance, CPU.reg, CPU.put, eq, raw28, raw7, BitVec.add_assoc]
  · have ne := fun h => complete (test'.mp h)
    simp [Crypto.RISCV64.Branch.taken, input, width, shifted, complete, BitVec.add_assoc]
    all_goals simp [CPU.advance, CPU.reg, CPU.put, raw28, raw7, BitVec.add_assoc]
    all_goals simp only [if_neg ne]
    all_goals simp [raw28, raw7, BitVec.add_assoc]

theorem encode_list_increment_effect (s : CPU) {guess : Nat}
    (width : s.reg 7#5 = BitVec.ofNat 64 guess) :
    let out := applySites s encodeListWidthAdvance
    out.pc = s.pc + (-24#64) ∧ out.reg 7#5 = BitVec.ofNat 64 (guess+1) ∧
      out.reg 14#5 = s.reg 14#5 ∧ out.mem = s.mem := by
  simp [applySites, encodeListWidthAdvance, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    width, BitVec.ofNat_add, BitVec.add_assoc]
  all_goals simp [CPU.advance, CPU.reg, CPU.put]

#print axioms encode_list_candidate_effect
#print axioms encode_list_test_effect
#print axioms encode_list_increment_effect

end Rlp.RISCV64
