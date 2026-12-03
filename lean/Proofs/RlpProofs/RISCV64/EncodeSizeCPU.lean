import Models.RISCV64HMACSHA256

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.RISCV64

def encodeSizeScalarPrepare : List Instruction :=
  [⟨.addi 2 2 (-32#64),2⟩, ⟨.store .double 1 2 0,2⟩, ⟨.store .double 9 2 8,2⟩,
    ⟨.store .double 18 2 16,2⟩, ⟨.add 9 0 12,2⟩, ⟨.add 18 0 13,2⟩]

def sizePrepareCPU (s : CPU) : CPU := Crypto.RISCV64.run encodeSizeScalarPrepare s

def sizeLinkCPU (s : CPU) : CPU := Crypto.HMACSHA256.RISCV64.Op.step (.jal 1 (-0xdc#64)) s

private theorem changePC_reg (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc}).reg r = s.reg r := rfl

theorem sizeLinkCPU_effect (s : CPU) :
    (sizeLinkCPU s).pc = s.pc + (-0xdc#64) ∧
      (∀ r, (sizeLinkCPU s).reg r = (s.put 1#5 (s.pc + 4#64)).reg r) ∧
      (sizeLinkCPU s).mem = s.mem := by
  simp only [sizeLinkCPU, Crypto.HMACSHA256.RISCV64.Op.step, changePC_reg, memory_put]
  exact ⟨rfl, fun _ => rfl, rfl⟩

set_option maxRecDepth 32768 in
theorem sizePrepareCPU_pc (s : CPU) : (sizePrepareCPU s).pc = s.pc + 12#64 := by
  simp [sizePrepareCPU, Crypto.RISCV64.run, encodeSizeScalarPrepare, Instruction.step, BitVec.add_assoc]

set_option maxRecDepth 32768 in
theorem sizePrepareCPU_reg (s : CPU) {r : Reg} (nonzero : r ≠ 0#5) :
    (sizePrepareCPU s).reg r =
      if r = 18#5 then s.reg 13#5 else if r = 9#5 then s.reg 12#5
        else if r = 2#5 then s.reg 2#5 - 32#64 else s.reg r := by
  have z (q : CPU) : q.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp [sizePrepareCPU, Crypto.RISCV64.run, encodeSizeScalarPrepare, Instruction.step,
    nonzero, z, BitVec.sub_eq_add_neg]

set_option maxRecDepth 32768 in
theorem sizePrepareCPU_mem (s : CPU) :
    let sp := s.reg 2#5 - 32#64
    (sizePrepareCPU s).mem = ((s.mem.write64 sp (s.reg 1#5)).write64 (sp + 8#64) (s.reg 9#5)).write64
      (sp + 16#64) (s.reg 18#5) := by
  simp [sizePrepareCPU, Crypto.RISCV64.run, encodeSizeScalarPrepare, Instruction.step,
    Width.store, BitVec.sub_eq_add_neg, BitVec.add_assoc]

#print axioms sizeLinkCPU_effect
#print axioms sizePrepareCPU_mem

end Rlp.RISCV64
