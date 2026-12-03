import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def measureOuterGuard : Op := scalar ⟨.branch .eq 14 0 0xa6, 2⟩

def measureSelect : List (Nat × Op) :=
  [ (0x1c, measureOuterGuard)
  , (0x1e, scalar ⟨.addi 14 14 (-1#64), 2⟩)
  , (0x20, scalar ⟨.slli 17 14 5, 4⟩)
  , (0x24, scalar ⟨.add 17 17 13, 2⟩)
  , (0x26, scalar ⟨.load .double 5 17 0, 4⟩)
  , (0x2a, scalar ⟨.addi 6 0 1, 2⟩)
  , (0x2c, scalar ⟨.branch .ne 5 6 0x40, 4⟩) ]

theorem measure_select_sites :
    ∀ row ∈ measureSelect, Routine.measure.opAt row.1 = some row.2 := by
  have checked : measureSelect.all (fun row => decide
      (Routine.measure.opAt row.1 = some row.2)) = true := by decide +kernel
  intro row member
  exact of_decide_eq_true (List.all_eq_true.mp checked row member)

theorem measure_outer_done (s : CPU) (complete : s.reg 14#5 = 0#64) :
    let out := measureOuterGuard.step s
    out.pc = s.pc + 0xa6#64 ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  have zeroReg : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp [measureOuterGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Branch.taken, complete, zeroReg]

def runMeasureSelect (s : CPU) : CPU :=
  measureSelect.foldl (fun here row => row.2.step here) s

private theorem record_address (a : Addr) (index : Nat) :
    (BitVec.ofNat 64 index <<< 5) + a = a + BitVec.ofNat 64 (32 * index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 32 + a = _
  rw [BitVec.add_comm _ a, ← BitVec.ofNat_mul, Nat.mul_comm index]

set_option maxRecDepth 32768 in
/-- The outer loop selects record i in reverse order and dispatches solely
    on the stored ABI kind word. -/
theorem measure_select_effect (s : CPU) {i : Nat} (leaf : Bool)
    (cursor : s.reg 14#5 = BitVec.ofNat 64 (i + 1)) (fits : i + 1 < 2^64)
    (record : Rlp.Layout.WordAt s.mem.read8 (s.reg 13#5) (32 * i) (if leaf then 1 else 2)) :
    let out := runMeasureSelect s
    out.reg 14#5 = BitVec.ofNat 64 i ∧ out.reg 17#5 = s.reg 13#5 + BitVec.ofNat 64 (32 * i) ∧
    out.reg 6#5 = 1#64 ∧
    out.pc = s.pc + (if leaf then 0x14#64 else 0x50#64) ∧ out.mem = s.mem := by
  have nz : BitVec.ofNat 64 (i + 1) ≠ 0#64 := by
    intro zero
    have number := congrArg BitVec.toNat zero
    change (i + 1) % (2^64) = 0 at number
    rw [Nat.mod_eq_of_lt fits] at number
    omega
  have minusOne : BitVec.ofNat 64 (i + 1) + (-1#64) = BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    change BitVec.ofNat 64 i + 0#64 = _
    simp
  have minusOne' : BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 = BitVec.ofNat 64 i := minusOne
  have kind := Rlp.Layout.read_word_at record
  have zeroReg : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp only [runMeasureSelect, measureSelect, measureOuterGuard, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  cases leaf <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, cursor, nz,
      minusOne', record_address, kind, zeroReg, BitVec.add_assoc]
  all_goals simp [CPU.reg, CPU.put, CPU.advance]

#print axioms measure_select_sites
#print axioms measure_select_effect

end Rlp.RISCV64
