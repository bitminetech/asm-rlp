import RlpProofs.RISCV64.EncodeSizeResult
import RlpProofs.RISCV64.EncodeSizeCPU
set_option maxRecDepth 65536


namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeSizePrologue : List (Nat × Op) :=
  [ (0, scalar ⟨.addi 2 2 (-32#64), 2⟩)
  , (2, scalar ⟨.store .double 1 2 0, 2⟩)
  , (4, scalar ⟨.store .double 9 2 8, 2⟩)
  , (6, scalar ⟨.store .double 18 2 16, 2⟩)
  , (8, scalar ⟨.add 9 0 12, 2⟩)
  , (10, scalar ⟨.add 18 0 13, 2⟩)
  , (12, .core (.core (.core (.jal 1 (-0xdc#64))))) ]

def encodeSizeEpilogue : List (Nat × Op) :=
  [ (0x26, scalar ⟨.load .double 1 2 0, 2⟩)
  , (0x28, scalar ⟨.load .double 9 2 8, 2⟩)
  , (0x2a, scalar ⟨.load .double 18 2 16, 2⟩)
  , (0x2c, scalar ⟨.addi 2 2 32, 2⟩)
  , (0x2e, scalar ⟨.ret, 2⟩) ]

theorem encode_size_wrapper_sites :
    ∀ row ∈ encodeSizePrologue ++ encodeSizeEpilogue, Routine.encodeSize.opAt row.1 = some row.2 := by
  have checked : (encodeSizePrologue ++ encodeSizeEpilogue).all (fun row => decide
      (Routine.encodeSize.opAt row.1 = some row.2)) = true := by decide +kernel
  intro row member
  exact of_decide_eq_true (List.all_eq_true.mp checked row member)

def encodeSizePrepare : List (Nat × Op) := encodeSizePrologue.take 6

def runEncodeSizePrepare (s : CPU) : CPU := sizePrepareCPU s

def encodeSizeJal : Op := .core (.core (.core (.jal 1 (-0xdc#64))))

def runEncodeSizePrologue (s : CPU) : CPU := sizeLinkCPU (runEncodeSizePrepare s)

theorem encode_size_run_prologue (s : CPU) :
    encodeSizePrologue.foldl (fun here row => row.2.step here) s = runEncodeSizePrologue s := by
  have linked : encodeSizePrologue.map Prod.snd = encodeSizeScalarPrepare.map scalar ++ [encodeSizeJal] := rfl
  calc
    _ = (encodeSizePrologue.map Prod.snd).foldl (fun here op => op.step here) s := List.foldl_map.symm
    _ = encodeSizeJal.step ((encodeSizeScalarPrepare.map scalar).foldl (fun here op => op.step here) s) := by
      rw [linked, List.foldl_append]
      rfl
    _ = encodeSizeJal.step (encodeSizeScalarPrepare.foldl (fun here i => (scalar i).step here) s) := by
      rw [List.foldl_map]
    _ = runEncodeSizePrologue s := rfl

def runEncodeSizeEpilogue (s : CPU) : CPU :=
  encodeSizeEpilogue.foldl (fun here row => row.2.step here) s

theorem encode_size_prologue (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base) :
    let sp := s.reg 2#5 - 32#64
    let out := runEncodeSizePrologue s
    out.pc = Routine.measure.address base ∧ out.reg 1#5 = s.pc + 16#64 ∧
      out.reg 2#5 = sp ∧ out.reg 9#5 = s.reg 12#5 ∧ out.reg 18#5 = s.reg 13#5 ∧
      (∀ j ∈ ([10#5,11#5,12#5] : List Crypto.RISCV64.Reg), out.reg j = s.reg j) ∧
      out.mem = ((s.mem.write64 sp (s.reg 1#5)).write64 (sp + 8#64) (s.reg 9#5)).write64
        (sp + 16#64) (s.reg 18#5) := by
  let pre := sizePrepareCPU s
  let out := sizeLinkCPU pre
  have headPC : pre.pc = s.pc + 12#64 := sizePrepareCPU_pc s
  obtain ⟨newPC, regs, memory⟩ := sizeLinkCPU_effect pre
  have destination : out.pc = Routine.measure.address base := by
    rw [newPC, headPC, pc]
    change (base + BitVec.ofNat 64 encodeSizeOffset) + 12#64 + (-0xdc#64) =
      base + BitVec.ofNat 64 measureOffset
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have stack : pre.reg 2#5 = s.reg 2#5 - 32#64 := by simpa using sizePrepareCPU_reg s (r := 2#5) (by decide)
  have s1 : pre.reg 9#5 = s.reg 12#5 := by simpa using sizePrepareCPU_reg s (r := 9#5) (by decide)
  have s2 : pre.reg 18#5 = s.reg 13#5 := by simpa using sizePrepareCPU_reg s (r := 18#5) (by decide)
  refine ⟨destination, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change out.reg 1#5 = _
    rw [regs, headPC]
    simp [BitVec.add_assoc]
  · change out.reg 2#5 = _
    rw [regs]
    simpa using stack
  · change out.reg 9#5 = _
    rw [regs]
    simpa using s1
  · change out.reg 18#5 = _
    rw [regs]
    simpa using s2
  · intro j member
    change out.reg j = s.reg j
    rw [regs]
    have nz : j ≠ 0#5 := fun h => by subst j; simp at member
    have usable := sizePrepareCPU_reg s nz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simpa using usable
  · exact memory.trans (sizePrepareCPU_mem s)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3500000 in
theorem encode_size_epilogue (s : CPU) {ret old9 old18 : Addr}
    (link : s.mem.read64 (s.reg 2#5) = ret)
    (save9 : s.mem.read64 (s.reg 2#5 + 8#64) = old9)
    (save18 : s.mem.read64 (s.reg 2#5 + 16#64) = old18) :
    let out := runEncodeSizeEpilogue s
    out.pc = ret &&& ~~~(1#64) ∧ out.reg 2#5 = s.reg 2#5 + 32#64 ∧
      out.reg 1#5 = ret ∧ out.reg 9#5 = old9 ∧ out.reg 18#5 = old18 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.mem = s.mem := by
  simp only [runEncodeSizeEpilogue, encodeSizeEpilogue, List.foldl_cons, List.foldl_nil, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  simp [Crypto.RISCV64.Width.load, link, save9, save18]
  simp [CPU.reg, CPU.put, CPU.advance]

#print axioms encode_size_wrapper_sites
#print axioms encode_size_prologue
#print axioms encode_size_epilogue

end Rlp.RISCV64
