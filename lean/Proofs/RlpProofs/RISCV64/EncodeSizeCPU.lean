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
  exact ⟨rfl, changePC_reg _ _, memory_put _ _ _⟩

private def alloc (s : CPU) := (s.advance 2).put 2#5 (s.reg 2#5 - 32#64)
private def save (s : CPU) (r : Reg) (off : Addr) :=
  (s.advance 2).write (s.mem.write64 (s.reg 2#5 + off) (s.reg r))
private def copy (s : CPU) (d r : Reg) := (s.advance 2).put d (s.reg r)

private theorem prepare_as (s : CPU) :
    sizePrepareCPU s = copy (copy (save (save (save (alloc s) 1#5 0#64) 9#5 8#64) 18#5 16#64) 9#5 12#5) 18#5 13#5 := by
  simp only [sizePrepareCPU, Crypto.RISCV64.run, encodeSizeScalarPrepare, List.foldl_cons,
    List.foldl_nil, Instruction.step, Width.store, copy, save, alloc, BitVec.sub_eq_add_neg,
    reg_zero, BitVec.zero_add] <;> rfl

private theorem immutableRegs (s : CPU) (r : Reg) (off : Addr) (q : Reg) :
    (save s r off).reg q = s.reg q := by simp only [save, reg_write, reg_advance]

private theorem allocReg (s : CPU) {r : Reg} (nz : r ≠ 0#5) :
    (alloc s).reg r = if r = 2#5 then s.reg 2#5 - 32#64 else s.reg r := by
  simp only [alloc, reg_put, reg_advance, if_neg nz]

private theorem copyReg (s : CPU) {d r q : Reg} (nz : q ≠ 0#5) :
    (copy s d r).reg q = if q = d then s.reg r else s.reg q := by
  simp only [copy, reg_put, reg_advance, if_neg nz]

theorem sizePrepareCPU_pc (s : CPU) : (sizePrepareCPU s).pc = s.pc + 12#64 := by
  rw [prepare_as]
  simp only [copy, save, alloc, pc_write, pc_put, pc_advance, BitVec.add_assoc] <;> rfl

theorem sizePrepareCPU_reg (s : CPU) {r : Reg} (nonzero : r ≠ 0#5) :
    (sizePrepareCPU s).reg r =
      if r = 18#5 then s.reg 13#5 else if r = 9#5 then s.reg 12#5
        else if r = 2#5 then s.reg 2#5 - 32#64 else s.reg r := by
  rw [prepare_as]
  simp only [copyReg _ nonzero, copyReg _ (q := 13#5) (by decide), immutableRegs,
    allocReg _ nonzero, allocReg _ (r := 12#5) (by decide), allocReg _ (r := 13#5) (by decide)] <;> rfl

theorem sizePrepareCPU_mem (s : CPU) :
    let sp := s.reg 2#5 - 32#64
    (sizePrepareCPU s).mem = ((s.mem.write64 sp (s.reg 1#5)).write64 (sp + 8#64) (s.reg 9#5)).write64
      (sp + 16#64) (s.reg 18#5) := by
  dsimp only
  rw [prepare_as]
  simp only [copy, memory_put, memory_advance]
  have saveMem (s : CPU) (r : Reg) (off : Addr) :
      (save s r off).mem = s.mem.write64 (s.reg 2#5 + off) (s.reg r) := by
    simp only [save, memory_write]
  simp only [saveMem, immutableRegs, allocReg _ (r := 2#5) (by decide),
    allocReg _ (r := 1#5) (by decide), allocReg _ (r := 9#5) (by decide),
    allocReg _ (r := 18#5) (by decide), alloc, memory_put, memory_advance, BitVec.add_zero] <;> rfl

#print axioms sizeLinkCPU_effect
#print axioms sizePrepareCPU_mem

end Rlp.RISCV64
