import RlpProofs.RISCV64.MeasureHeader

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Instruction Reg)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def HeaderLoop.addOffset : HeaderLoop → Nat
  | .leaf => 0x64
  | .list => 0xb0

def HeaderLoop.addend : HeaderLoop → Reg
  | .leaf => 7
  | .list => 31

def HeaderLoop.addLength (h : HeaderLoop) : Op :=
  scalar ⟨.add 30 30 h.addend, 2⟩

def HeaderLoop.checkCarry (h : HeaderLoop) : Op :=
  scalar ⟨.branch .ltu 30 h.addend (BitVec.ofNat 64 (0xca - (h.addOffset + 2))), 4⟩

def measureStoreJump : Op := scalar ⟨.jump 0x4c, 2⟩

theorem HeaderLoop.add_sites (h : HeaderLoop) :
    Routine.measure.opAt h.addOffset = some h.addLength ∧
    Routine.measure.opAt (h.addOffset + 2) = some h.checkCarry ∧
    Routine.measure.opAt 0x6a = some measureStoreJump := by
  cases h <;> decide +kernel

def HeaderLoop.addStep (h : HeaderLoop) (s : CPU) : CPU :=
  h.checkCarry.step (h.addLength.step s)

theorem HeaderLoop.add_carry_pc (h : HeaderLoop) (s : CPU) :
    let out := h.addStep s
    out.pc = s.pc + (if 2^64 ≤ (s.reg 30#5).toNat + (s.reg h.addend).toNat then
      BitVec.ofNat 64 (0xca - h.addOffset) else 6#64) := by
  have cmp : (s.reg 30#5 + s.reg h.addend).ult (s.reg h.addend) =
      decide (2^64 ≤ (s.reg 30#5).toNat + (s.reg h.addend).toNat) := by
    by_cases carry : 2^64 ≤ (s.reg 30#5).toNat + (s.reg h.addend).toNat
    · rw [decide_eq_true carry]
      exact decide_eq_true ((add_wraps_iff _ _).mpr carry)
    · rw [decide_eq_false carry]
      exact decide_eq_false (fun wraps => carry ((add_wraps_iff _ _).mp wraps))
  cases h <;>
    simp only [HeaderLoop.addend] at cmp <;>
    simp [HeaderLoop.addStep, HeaderLoop.checkCarry, HeaderLoop.addLength, HeaderLoop.addOffset,
      HeaderLoop.addend, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Crypto.RISCV64.Branch.taken, BitVec.add_assoc] <;> split <;> simp_all
  all_goals
    rw [if_neg (by omega), BitVec.add_assoc]
    rfl

theorem HeaderLoop.add_carry_effect (h : HeaderLoop) (s : CPU) :
    let out := h.addStep s
    out.reg 30#5 = s.reg 30#5 + s.reg h.addend ∧ out.mem = s.mem := by
  cases h <;> simp [HeaderLoop.addStep, HeaderLoop.checkCarry, HeaderLoop.addLength,
    HeaderLoop.addOffset, HeaderLoop.addend, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] <;>
    split <;> simp [CPU.reg, CPU.put, CPU.advance]

#print axioms HeaderLoop.add_sites
#print axioms HeaderLoop.add_carry_pc
#print axioms HeaderLoop.add_carry_effect

end Rlp.RISCV64
