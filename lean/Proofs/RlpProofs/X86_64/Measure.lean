import RlpProofs.X86_64.Layout
import X86.Theorems

namespace Rlp.X86_64

open X86

private def atRegister (register : GPR) (offset : Val := 0) : Ea :=
  { base := some register, disp := offset }

def measurePrefixForms : List (Nat × Form × Nat) := [
  ⟨0x280, .move .q (.reg .r8) (.mem (atRegister .rdi 8)), 4⟩,
  ⟨0x284, .binary .add .q (.reg .r8) (.reg .rdi), 3⟩,
  ⟨0x287, .move .q (.reg .r9) (.mem (atRegister .rdi 16)), 4⟩,
  ⟨0x28b, .move .q (.reg .rax) (.mem (atRegister .rsi 8)), 4⟩,
  ⟨0x28f, .binary .add .q (.reg .rsi) (.reg .rax), 3⟩,
  ⟨0x292, .address .q .rax { index := some .r9, scale := .s8, disp := 8 }, 8⟩,
  ⟨0x29a, .binary .cmp .q (.mem (atRegister .rdx)) (.reg .rax), 3⟩
]

def measurePrefix : List Instr :=
  measurePrefixForms.map fun (_, form, length) => ⟨form.operation, length⟩

theorem measurePrefix_image : measurePrefixForms.all
    (fun (offset, form, length) => decide (imageDecode offset = some (form, length))) = true := by
  decide +kernel

def measureCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdi + 16)

def measureScratch (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdx)

private theorem step_cmp_word_memory {s : Cpu} {length : Nat} (h : s.ms = none)
    (ea : Ea) (source : GPR) (unlocked : ea.lock = false) :
    X86.step ⟨.bin .cmp .q (.mem ea) (.reg source), length⟩ s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 length)))
          (s.getReg .q source) s.flags,
        rip := s.rip + BitVec.ofNat 64 length } := by
  simp [X86.step, Cpu.stopped, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip,
    wellFormed2, Operand.isMem, h, unlocked]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
/-- The machine instructions that prepare and compare the scratch size use the
actual Items count and Scratch header. This prefix touches no output memory. -/
theorem measure_prefix_cpu (s : Cpu) (live : s.ms = none) :
    let next := X86.run measurePrefix s
    next.rip = s.rip + 29 ∧ next.mem = s.mem ∧ next.ms = none ∧
      next.regs.get .rsp = s.regs.get .rsp ∧
      next.regs.get .r9 = measureCount s ∧
      next.regs.get .rax = measureCount s * 8 + 8 ∧
      next.flags.cf = decide ((measureScratch s).toNat < (measureCount s * 8 + 8).toNat) := by
  simp only [X86.run, measurePrefix, measurePrefixForms, List.map_cons, List.map_nil, Form.operation,
    List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .r8 (atRegister .rdi 8) live rfl]
  rw [step_add_reg_reg .q .r8 .rdi ?_]
  all_goals try exact live
  rw [step_mov_reg_mem .q .r9 (atRegister .rdi 16) ?_ rfl]
  all_goals try exact live
  rw [step_mov_reg_mem .q .rax (atRegister .rsi 8) ?_ rfl]
  all_goals try exact live
  rw [step_add_reg_reg .q .rsi .rax ?_]
  all_goals try exact live
  rw [step_lea _ _ _ ?_ rfl]
  all_goals try exact live
  rw [step_cmp_word_memory ?_ _ _ rfl]
  all_goals try exact live
  simp [atRegister, measureCount, measureScratch, Ea.addr, Ea.offset, Scale.toVal,
    Cpu.getReg, Value.uval, Value.writeView, Flags.sub, Flags.subCF,
    BitVec.add_assoc, Regs.get_set_ne, live] <;> rfl

def measureRefusalForms : List (Nat × Form × Nat) := [
  ⟨0x29d, .branch .b 0xae, 6⟩,
  ⟨0x351, .move .d (.reg .rax) (.imm 1), 5⟩,
  ⟨0x356, .ret, 1⟩
]

theorem measureRefusal_image : measureRefusalForms.all
    (fun (offset, form, length) => decide (imageDecode offset = some (form, length))) = true := by
  decide +kernel

/-- The taken scratch-capacity branch returns status one using the caller's
saved link, leaving architectural memory and all non-result registers intact. -/
theorem measure_refusal_tail (s : Cpu) (live : s.ms = none) (carry : s.flags.cf = true)
    (target : canonical (s.rip + 0xb4) = true)
    (returnLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.run (measureRefusalForms.map fun (_, form, length) => ⟨form.operation, length⟩) s =
      { s with
        regs := (s.regs.set .rax 1).set .rsp (s.regs.get .rsp + 8),
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  have checked : Cc.b.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 6 + 0xae) = true := by
    intro _
    simpa [BitVec.add_assoc] using target
  simp only [X86.run, measureRefusalForms, List.map_cons, List.map_nil, Form.operation,
    List.foldl_cons, List.foldl_nil]
  rw [step_jcc .b 0xae live checked]
  rw [step_mov_reg_imm _ _ _ ?_]
  all_goals try exact live
  rw [step_ret_taken ?_ ?_]
  all_goals try exact live
  · simp [Cc.eval, carry, Cpu.setReg, Cpu.readMem, Value.writeView, Regs.get_set_ne] <;> rfl
  · simpa [Cpu.readMem, Regs.get_set_ne] using returnLink

set_option maxRecDepth 10000 in
/-- The fetched capacity refusal has three instructions and reads just the
caller link. The host grants the three code intervals and the link word. -/
theorem measure_refusal_loaded (base : Val) (allowed : Access → Bool) (s : Cpu) (tick : Nat)
    (pc : s.rip = base + 0x29d) (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (carry : s.flags.cf = true)
    (target : canonical (base + 0x351) = true)
    (returnLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (branchGrant : allowed ⟨.fetch, base + 0x29d, 6⟩ = true)
    (statusGrant : allowed ⟨.fetch, base + 0x351, 5⟩ = true)
    (returnGrant : allowed ⟨.fetch, base + 0x356, 1⟩ = true)
    (linkGrant : allowed ⟨.read, s.regs.get .rsp, 8⟩ = true) :
    ∃ trace, runUntilReturn base allowed sequential 3 0 tick s =
      some ({ s with
        regs := (s.regs.set .rax 1).set .rsp (s.regs.get .rsp + 8),
        rip := s.mem.readSize .q (s.regs.get .rsp) }, trace) ∧
      trace.length = 3 := by
  let setStatus : Form := .move .d (.reg .rax) (.imm 1)
  let afterBranch : Cpu := { s with rip := base + 0x351 }
  let afterStatus : Cpu := { s with rip := base + 0x356, regs := s.regs.set .rax 1 }
  let finished : Cpu := { s with
    regs := (s.regs.set .rax 1).set .rsp (s.regs.get .rsp + 8),
    rip := s.mem.readSize .q (s.regs.get .rsp) }
  have branchSem : X86.step ⟨(Form.branch .b 0xae).operation, 6⟩ s = afterBranch := by
    have safe : Cc.b.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 6 + 0xae) = true := by
      intro _
      simpa [pc, BitVec.add_assoc] using target
    rw [Form.operation, step_jcc .b 0xae live safe]
    simp [afterBranch, Cc.eval, carry, pc, BitVec.add_assoc]
  have statusSem : X86.step ⟨setStatus.operation, 5⟩ afterBranch = afterStatus := by
    change X86.step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ afterBranch = afterStatus
    rw [step_mov_reg_imm .d .rax 1 (by exact live)]
    simp [afterBranch, afterStatus, Value.writeView, BitVec.add_assoc] <;> rfl
  have retSem : X86.step ⟨Form.ret.operation, 1⟩ afterStatus = finished := by
    change X86.step ⟨.ret, 1⟩ afterStatus = finished
    have safe : canonical (afterStatus.readMem .q (afterStatus.regs.get .rsp)) = true := by
      simpa [afterStatus, Cpu.readMem, Regs.get_set_ne] using returnLink
    rw [step_ret_taken (by exact live) safe]
    simp [afterStatus, finished, Cpu.setReg, Cpu.readMem, Value.writeView, Regs.get_set_ne]
  have branchStep := stepLoaded_of_image (allowed := allowed) loaded pc
    (show imageDecode 0x29d = some (.branch .b 0xae, 6) by decide +kernel) live
    (by
      change (allowed ⟨.fetch, s.rip, 6⟩ && true) = true
      simpa only [pc, Bool.and_true] using branchGrant)
    (by rw [branchSem]; exact live)
  have statusStep := stepLoaded_of_image (allowed := allowed) (state := afterBranch) loaded rfl
    (show imageDecode 0x351 = some (setStatus, 5) by decide +kernel) live
    (by
      change (allowed ⟨.fetch, base + 0x351, 5⟩ && true) = true
      simpa only [Bool.and_true] using statusGrant)
    (by rw [statusSem]; exact live)
  have returnStep := stepLoaded_of_image (allowed := allowed) (state := afterStatus) loaded rfl
    (show imageDecode 0x356 = some (.ret, 1) by decide +kernel) live
    (by
      change (allowed ⟨.fetch, base + 0x356, 1⟩ &&
        (allowed ⟨.read, (s.regs.set .rax 1).get .rsp, 8⟩ && true)) = true
      have stack : (s.regs.set .rax 1).get .rsp = s.regs.get .rsp := by simp [Regs.get_set_ne]
      rw [stack, returnGrant, linkGrant]
      rfl)
    (by rw [retSem]; exact live)
  rw [branchSem] at branchStep
  rw [statusSem] at statusStep
  rw [retSem] at returnStep
  refine ⟨[observation (.branch .b 0xae) 6 s, observation setStatus 5 afterBranch,
    observation .ret 1 afterStatus], ?_, rfl⟩
  exact runUntilReturn_prepend branchStep (.inl (by decide))
    (runUntilReturn_prepend statusStep (.inl (by decide)) (runUntilReturn_return returnStep))

end Rlp.X86_64
