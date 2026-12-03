import RlpProofs.RISCV64.EncodeSizeResult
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

private def stackPointer (s : CPU) : Addr := s.reg 2#5 - 32#64

private def savedLinkMemory (s : CPU) := s.mem.write64 (stackPointer s) (s.reg 1#5)
private def savedS1Memory (s : CPU) := (savedLinkMemory s).write64 (stackPointer s + 8#64) (s.reg 9#5)
private def savedS2Memory (s : CPU) := (savedS1Memory s).write64 (stackPointer s + 16#64) (s.reg 18#5)

private def afterAllocation (s : CPU) : CPU := (s.put 2#5 (stackPointer s)).advance 2
private def afterLinkStore (s : CPU) : CPU := ((afterAllocation s).write (savedLinkMemory s)).advance 2
private def afterS1Store (s : CPU) : CPU := ((afterLinkStore s).write (savedS1Memory s)).advance 2
private def afterS2Store (s : CPU) : CPU := ((afterS1Store s).write (savedS2Memory s)).advance 2
private def afterS1Move (s : CPU) : CPU := ((afterS2Store s).put 9#5 (s.reg 12#5)).advance 2

def runEncodeSizePrepare (s : CPU) : CPU :=
  ((afterS1Move s).put 18#5 (s.reg 13#5)).advance 2

def encodeSizeJal : Op := .core (.core (.core (.jal 1 (-0xdc#64))))

def runEncodeSizePrologue (s : CPU) : CPU := encodeSizeJal.step (runEncodeSizePrepare s)

private theorem allocation_step (s : CPU) : encodeSizePrologue[0].2.step s = afterAllocation s := by
  simp [encodeSizePrologue, afterAllocation, stackPointer, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.put, CPU.advance, BitVec.sub_eq_add_neg]

private theorem store0_step (s : CPU) : encodeSizePrologue[1].2.step (afterAllocation s) = afterLinkStore s := by
  have currentSP : (afterAllocation s).reg 2#5 = stackPointer s := by simp [afterAllocation]
  have value : (afterAllocation s).reg 1#5 = s.reg 1#5 := by simp [afterAllocation]
  have mem : (afterAllocation s).mem = s.mem := by simp [afterAllocation]
  simp [encodeSizePrologue, afterLinkStore, savedLinkMemory, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.store, currentSP, value, mem]

private theorem store8_step (s : CPU) : encodeSizePrologue[2].2.step (afterLinkStore s) = afterS1Store s := by
  have currentSP : (afterLinkStore s).reg 2#5 = stackPointer s := by simp [afterLinkStore, afterAllocation]
  have value : (afterLinkStore s).reg 9#5 = s.reg 9#5 := by simp [afterLinkStore, afterAllocation]
  have mem : (afterLinkStore s).mem = savedLinkMemory s := by simp [afterLinkStore]
  simp [encodeSizePrologue, afterS1Store, savedS1Memory, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.store, currentSP, value, mem]

private theorem store16_step (s : CPU) : encodeSizePrologue[3].2.step (afterS1Store s) = afterS2Store s := by
  have currentSP : (afterS1Store s).reg 2#5 = stackPointer s := by
    simp [afterS1Store, afterLinkStore, afterAllocation]
  have val : (afterS1Store s).reg 18#5 = s.reg 18#5 := by
    simp [afterS1Store, afterLinkStore, afterAllocation]
  have mem : (afterS1Store s).mem = savedS1Memory s := by simp [afterS1Store]
  simp [encodeSizePrologue, afterS2Store, savedS2Memory, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.store, currentSP, val, mem, CPU.advance, CPU.write]

private theorem move9_step (s : CPU) : encodeSizePrologue[4].2.step (afterS2Store s) = afterS1Move s := by
  have kept : (afterS2Store s).reg 12#5 = s.reg 12#5 := by
    simp [afterS2Store, afterS1Store, afterLinkStore, afterAllocation]
  have zr : (afterS2Store s).reg 0#5 = 0#64 := by simp [Crypto.RISCV64.CPU.reg]
  simp [encodeSizePrologue, afterS1Move, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.put, CPU.advance, kept, zr]

private theorem move18_step (s : CPU) :
    encodeSizePrologue[5].2.step (afterS1Move s) = runEncodeSizePrepare s := by
  have kept : (afterS1Move s).reg 13#5 = s.reg 13#5 := by
    simp [afterS1Move, afterS2Store, afterS1Store, afterLinkStore, afterAllocation]
  have zr : (afterS1Move s).reg 0#5 = 0#64 := by simp [Crypto.RISCV64.CPU.reg]
  simp [encodeSizePrologue, runEncodeSizePrepare, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.put, CPU.advance, kept, zr]

theorem encode_size_run_prologue (s : CPU) :
    encodeSizePrologue.foldl (fun here row => row.2.step here) s = runEncodeSizePrologue s := by
  change encodeSizeJal.step (encodeSizePrologue[5].2.step (encodeSizePrologue[4].2.step
    (encodeSizePrologue[3].2.step (encodeSizePrologue[2].2.step (encodeSizePrologue[1].2.step
      (encodeSizePrologue[0].2.step s)))))) = _
  rw [allocation_step, store0_step, store8_step, store16_step, move9_step, move18_step]
  rfl

def runEncodeSizeEpilogue (s : CPU) : CPU :=
  encodeSizeEpilogue.foldl (fun here row => row.2.step here) s

private theorem projectJump (s : CPU) :
    (encodeSizeJal.step s).pc = s.pc + (-0xdc#64) ∧
    (∀ r, (encodeSizeJal.step s).reg r = (s.put 1#5 (s.pc + 4#64)).reg r) ∧
    (encodeSizeJal.step s).mem = s.mem := by
  simp only [encodeSizeJal, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, BitVec.ofNat_eq_ofNat,
    replacedPC_reg, Crypto.RISCV64.memory_put]
  exact ⟨rfl, fun _ => rfl, rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3500000 in
private theorem encode_size_prepare_regs (s : CPU) {r : Crypto.RISCV64.Reg} (nz : r ≠ 0#5) :
    (runEncodeSizePrepare s).reg r =
      if r = 18#5 then s.reg 13#5 else if r = 9#5 then s.reg 12#5
      else if r = 2#5 then s.reg 2#5 + (-32#64) else s.reg r := by
  have zero (t : CPU) : t.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp [runEncodeSizePrepare, afterS1Move, afterS2Store, afterS1Store, afterLinkStore, afterAllocation,
    stackPointer, BitVec.sub_eq_add_neg, nz]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3500000 in
private theorem encode_size_prepare_mem (s : CPU) :
    let sp := s.reg 2#5 - 32#64
    (runEncodeSizePrepare s).mem = ((s.mem.write64 sp (s.reg 1#5)).write64 (sp + 8#64)
      (s.reg 9#5)).write64 (sp + 16#64) (s.reg 18#5) := by
  simp [runEncodeSizePrepare, afterS1Move, afterS2Store, afterS1Store, afterLinkStore, afterAllocation,
    savedS2Memory, savedS1Memory, savedLinkMemory, stackPointer]

set_option maxRecDepth 32768 in
theorem encode_size_prologue (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base) :
    let sp := s.reg 2#5 - 32#64
    let out := runEncodeSizePrologue s
    out.pc = Routine.measure.address base ∧ out.reg 1#5 = s.pc + 16#64 ∧
      out.reg 2#5 = sp ∧ out.reg 9#5 = s.reg 12#5 ∧ out.reg 18#5 = s.reg 13#5 ∧
      (∀ j ∈ ([10#5,11#5,12#5] : List Crypto.RISCV64.Reg), out.reg j = s.reg j) ∧
      out.mem = ((s.mem.write64 sp (s.reg 1#5)).write64 (sp + 8#64) (s.reg 9#5)).write64
        (sp + 16#64) (s.reg 18#5) := by
  have targetPC : s.pc + (-0xd0#64) = Routine.measure.address base := by
    rw [pc]
    change base + BitVec.ofNat 64 encodeSizeOffset + (-0xd0#64) = base + BitVec.ofNat 64 measureOffset
    rw [BitVec.add_assoc]
    rfl
  let prep := runEncodeSizePrepare s
  have prepPC : prep.pc = s.pc + 12#64 := by
    simp [prep, runEncodeSizePrepare, afterS1Move, afterS2Store, afterS1Store, afterLinkStore,
      afterAllocation, BitVec.add_assoc]
  obtain ⟨pcJump, regs, memory⟩ := projectJump prep
  have firstPC : (runEncodeSizePrologue s).pc = s.pc + (-0xd0#64) := by
    change (encodeSizeJal.step prep).pc = _
    rw [pcJump, prepPC, BitVec.add_assoc]
    rfl
  refine ⟨firstPC.trans targetPC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (encodeSizeJal.step prep).reg 1#5 = _
    rw [regs, prepPC]
    simp [BitVec.add_assoc]
  · change (encodeSizeJal.step prep).reg 2#5 = _
    rw [regs]
    simpa [BitVec.sub_eq_add_neg] using encode_size_prepare_regs s (r := 2#5) (by decide)
  · change (encodeSizeJal.step prep).reg 9#5 = _
    rw [regs]
    simpa using encode_size_prepare_regs s (r := 9#5) (by decide)
  · change (encodeSizeJal.step prep).reg 18#5 = _
    rw [regs]
    simpa using encode_size_prepare_regs s (r := 18#5) (by decide)
  · intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals change (encodeSizeJal.step prep).reg _ = _; rw [regs]
    all_goals simpa using encode_size_prepare_regs s (by decide)
  · change (encodeSizeJal.step prep).mem = _
    rw [memory]
    exact encode_size_prepare_mem s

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
