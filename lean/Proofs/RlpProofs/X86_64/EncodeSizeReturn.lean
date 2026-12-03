import RlpProofs.X86_64.EncodeSizePrologue

namespace Rlp.X86_64

open X86

private def unalign : Form := .binary .add .q (.reg .rsp) (.imm 8)
private def restoreP : Form := .pop .rbp
private def restoreB : Form := .pop .rbx

@[simp] private theorem wrapper_pop_accesses (state : Cpu) (width : Nat) (r : GPR) :
    (Form.pop r).accesses width state = [⟨.read, state.regs.get .rsp, 8⟩] := rfl

def encodeSizeReturnTrace (base sp : Val) : List Event :=
  [stackEvent sp (traceMark base 0x38b 4),
   stackEvent (sp + 8) (traceMark base 0x38f 1 [⟨.read, sp + 8, 8⟩]),
   stackEvent (sp + 16) (traceMark base 0x390 1 [⟨.read, sp + 16, 8⟩]),
   stackEvent (sp + 24) (traceMark base 0x391 1 [⟨.read, sp + 24, 8⟩])]

set_option maxRecDepth 12000 in
/-- The actual encode_size epilogue skips alignment padding, restores the
two SysV callee-saved registers, and returns through the caller's saved RIP. -/
theorem encode_size_returns {base : Val} {state : Cpu} {allowed : Access → Bool}
    {savedRBP savedRBX link : Val} (tick : Nat)
    (pc : state.rip = base + 0x38b) (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (safe : canonical link = true)
    (savedP : state.mem.readSize .q (state.regs.get .rsp + 8) = savedRBP)
    (savedB : state.mem.readSize .q (state.regs.get .rsp + 16) = savedRBX)
    (savedIP : state.mem.readSize .q (state.regs.get .rsp + 24) = link)
    (fetch : ∀ row ∈ [(0x38b, 4), (0x38f, 1), (0x390, 1), (0x391, 1)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : ∀ delta ∈ [8, 16, 24], allowed ⟨.read, state.regs.get .rsp + BitVec.ofNat 64 delta, 8⟩ = true) :
    ∃ out trace, runUntilReturn base allowed sequential 4 0 tick state = some (out, trace) ∧
      out.rip = link ∧ out.regs.get .rsp = state.regs.get .rsp + 32 ∧
      out.regs.get .rbp = savedRBP ∧ out.regs.get .rbx = savedRBX ∧ out.mem = state.mem ∧
      out.ms = none ∧ out.flags.df = state.flags.df ∧ trace.length = 4 ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → out.regs.get r = state.regs.get r) ∧
      trace = encodeSizeReturnTrace base (state.regs.get .rsp) := by
  let sp := state.regs.get .rsp
  let one : Cpu := { state with
    regs := state.regs.set .rsp (sp + 8)
    flags := Flags.add .q sp 8 state.flags
    rip := base + 0x38f }
  let two : Cpu := { one with regs := (state.regs.set .rsp (sp + 16)).set .rbp savedRBP, rip := base + 0x390 }
  let three : Cpu := { two with
    regs := (two.regs.set .rsp (sp + 24)).set .rbx savedRBX, rip := base + 0x391 }
  let out : Cpu := { three with regs := three.regs.set .rsp (sp + 32), rip := link }
  have sem0 : X86.step ⟨unalign.operation, 4⟩ state = one := by
    simp [unalign, Form.operation, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.addResult,
      one, sp, pc, BitVec.add_assoc] <;> rfl
  have oneSp : one.regs.get .rsp = sp + 8 := Regs.get_set_same state.regs .rsp (sp + 8)
  have twoSp : two.regs.get .rsp = sp + 16 := by simp [two, Regs.get_set_ne]
  have threeSp : three.regs.get .rsp = sp + 24 := by simp [three, Regs.get_set_ne]
  have sem1 : X86.step ⟨restoreP.operation, 1⟩ one = two := by
    change X86.step ⟨.pop .q (.reg .rbp), 1⟩ one = _
    rw [step_pop_reg .q .rbp (by exact live) (by decide), oneSp, show one.mem = state.mem from rfl, savedP]
    simp [one, two, BitVec.add_assoc] <;> rfl
  have sem2 : X86.step ⟨restoreB.operation, 1⟩ two = three := by
    change X86.step ⟨.pop .q (.reg .rbx), 1⟩ two = _
    rw [step_pop_reg .q .rbx (by exact live) (by decide), twoSp, show two.mem = state.mem from rfl, savedB]
    simp [three, two, BitVec.add_assoc] <;> rfl
  have sem3 : X86.step ⟨Form.ret.operation, 1⟩ three = out := by
    change X86.step ⟨.ret, 1⟩ three = _
    have linkValue : three.readMem .q (three.regs.get .rsp) = link := by
      rw [threeSp, Cpu.readMem, show three.mem = state.mem from rfl]
      exact savedIP
    have linkOk : canonical (three.readMem .q (three.regs.get .rsp)) = true := by rwa [linkValue]
    rw [step_ret_taken (by exact live) linkOk, linkValue]
    simp [out, Cpu.setReg, threeSp, BitVec.add_assoc] <;> rfl
  have stage0 := stepLoaded_of_image loaded pc
    (show imageDecode 0x38b = some (unalign, 4) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 4⟩ && true) = true
      simpa only [pc, Bool.and_true] using fetch (0x38b, 4) (by simp))
    (by rw [sem0]; exact live)
  have stage1 := stepLoaded_of_image (state := one) loaded rfl
    (show imageDecode 0x38f = some (restoreP, 1) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x38f, 1⟩ && (allowed ⟨.read, one.regs.get .rsp, 8⟩ && true)) = true
      rw [oneSp, show allowed ⟨.fetch, base + 0x38f, 1⟩ = true from fetch (0x38f, 1) (by simp),
        show allowed ⟨.read, sp + 8, 8⟩ = true from read 8 (by simp)]
      rfl)
    (by rw [sem1]; exact live)
  have stage2 := stepLoaded_of_image (state := two) loaded rfl
    (show imageDecode 0x390 = some (restoreB, 1) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x390, 1⟩ && (allowed ⟨.read, two.regs.get .rsp, 8⟩ && true)) = true
      rw [twoSp, show allowed ⟨.fetch, base + 0x390, 1⟩ = true from fetch (0x390, 1) (by simp),
        show allowed ⟨.read, sp + 16, 8⟩ = true from read 16 (by simp)]
      rfl)
    (by rw [sem2]; exact live)
  have stage3 := stepLoaded_of_image (state := three) loaded rfl
    (show imageDecode 0x391 = some (.ret, 1) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x391, 1⟩ && (allowed ⟨.read, three.regs.get .rsp, 8⟩ && true)) = true
      rw [threeSp, show allowed ⟨.fetch, base + 0x391, 1⟩ = true from fetch (0x391, 1) (by simp),
        show allowed ⟨.read, sp + 24, 8⟩ = true from read 24 (by simp)]
      rfl)
    (by rw [sem3]; exact live)
  rw [sem0] at stage0
  rw [sem1] at stage1
  rw [sem2] at stage2
  rw [sem3] at stage3
  refine ⟨out, [observation unalign 4 state, observation restoreP 1 one, observation restoreB 1 two,
      observation .ret 1 three], ?_, rfl, by simp [out, sp], ?_, ?_, rfl, live, rfl, rfl, ?_, ?_⟩
  · exact runUntilReturn_prepend stage0 (.inl (by decide))
      (runUntilReturn_prepend stage1 (.inl (by decide))
        (runUntilReturn_prepend stage2 (.inl (by decide)) (runUntilReturn_return stage3)))
  · simp [out, three, two, Regs.get_set_ne]
  · simp [out, three, two, Regs.get_set_ne]
  · intro r sp rbp rbx
    simp [out, three, two, Regs.get_set_ne, Ne.symm sp, Ne.symm rbp, Ne.symm rbx]

  · simp [encodeSizeReturnTrace, stackEvent, traceMark, observation, unalign, restoreP, restoreB,
      pc, oneSp, twoSp, threeSp, one, two, three, sp, Regs.get_set_ne] <;> rfl

end Rlp.X86_64
