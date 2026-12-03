import RlpProofs.RISCV64.EncodeBodySites

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem encode_leaf_choice_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x8a#64) :
    ControlPath .encode base s (positionRows s encodeLeafHeaderChoice)
      (applySites s encodeLeafHeaderChoice) := by
  have linked : ∀ row ∈ encodeLeafHeaderChoice, Routine.encode.opAt row.1 = some row.2 := by
    have checked : encodeLeafHeaderChoice.all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  apply ControlPath.of_rows _ linked
  intro j bound
  change j < 2 at bound
  interval_cases j <;>
    simp only [encodeLeafHeaderChoice, List.take_succ_cons, List.take_zero, List.foldl_cons,
      List.foldl_nil, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

theorem encode_leaf_choice_effect (s : CPU) {length : Nat}
    (width : s.reg 14#5 = BitVec.ofNat 64 length) (fits : length < 2^64) :
    let out := applySites s encodeLeafHeaderChoice
    out.pc = s.pc + (if length < 56 then 8#64 else 20#64) ∧
      out.mem = s.mem ∧ (∀ r, r ≠ (6 : Reg) → out.reg r = s.reg r) := by
  have compare : (BitVec.ofNat 64 length).ult 56#64 = decide (length < 56) := by
    rw [BitVec.ult_eq_decide]
    change decide (length % (2^64) < 56) = _
    rw [Nat.mod_eq_of_lt fits]
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  refine ⟨?_, ?_, ?_⟩
  · by_cases short : length < 56 <;>
      simp [applySites, encodeLeafHeaderChoice, Op.step, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Instruction.step, Crypto.RISCV64.Branch.taken, width, zero, compare, short, BitVec.add_assoc]
  · simp [applySites, encodeLeafHeaderChoice, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.reg_zero]
    split <;> rfl
  · intro r h
    apply measure_frame_rows
    have verified : encodeLeafHeaderChoice.all (fun row =>
        (measureWrites row.2).all (fun dest => decide (dest = 6#5))) = true := by decide
    intro row seen wrote
    exact h (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp verified row seen) r wrote))

theorem encode_byte_width_enter (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x9e#64) :
    let out := applySites s encodeByteWidthEnter
    ControlPath .encode base s (positionRows s encodeByteWidthEnter) out ∧
      out.pc = Routine.encode.address base + 0xa2#64 ∧ out.reg 5#5 = s.reg 14#5 ∧
      out.reg 7#5 = 0#64 ∧ out.mem = s.mem := by
  have linked : ∀ row ∈ encodeByteWidthEnter, Routine.encode.opAt row.1 = some row.2 := by
    have checked : encodeByteWidthEnter.all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  refine ⟨ControlPath.of_rows _ linked ?_, ?_, ?_, ?_, rfl⟩
  · intro j bound
    change j < 2 at bound
    interval_cases j <;>
      simp only [encodeByteWidthEnter, List.take_succ_cons, List.take_zero, List.foldl_cons,
        List.foldl_nil, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
        Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl
  · change (s.pc + 2#64) + 2#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  · simp [applySites, encodeByteWidthEnter, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.reg_zero]
    exact Crypto.RISCV64.reg_zero s
  · simp [applySites, encodeByteWidthEnter, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.reg_zero]

#print axioms encode_leaf_choice_control
#print axioms encode_leaf_choice_effect
#print axioms encode_byte_width_enter

end Rlp.RISCV64
