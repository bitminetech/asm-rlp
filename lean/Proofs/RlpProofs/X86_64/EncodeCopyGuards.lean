import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86

set_option maxRecDepth 12000 in
/-- The actual comparison at the top of the word loop transfers the
remaining zero to seven bytes to the byte loop. -/
theorem encode_copy_word_exit
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x4a7) (live : state.ms = none)
    (image : ImageLoaded base state.mem) (small : (state.regs.get .r9).toNat < 8)
    (safe : canonical (base + 0x4c1) = true)
    (f0 : allowed ⟨.fetch, base + 0x4a7, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x4ab, 2⟩ = true)
    (continues : ∀ next, next.rip = base + 0x4c1 → next.ms = none → next.mem = state.mem →
      next.regs = state.regs → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧ head = (wordCopyGate base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let checked := immediateState base 0x4ab .cmp .r9 8 state
  let next := linkedBranchResult base 0x4ad 0x4c1 true checked
  have decision : Cc.b.eval checked.flags = true := by
    rw [immediate_cmp_b, decide_eq_true_eq]
    exact small
  have first := linked_imm (op := .cmp)
    (show imageDecode 0x4a7 = some (.binary .cmp .q (.reg .r9) (.imm 8), 4) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  have second := linked_branch
    (show imageDecode 0x4ab = some (.branch .b 0x14, 2) by decide +kernel)
    (state := checked) rfl image live decision
    (yes := 0x4c1) (by decide +kernel) (fun _ => safe) f1
  obtain ⟨out, tail, run, fields⟩ := continues next rfl live rfl rfl rfl
  exact ⟨out, [observation (.binary .cmp .q (.reg .r9) (.imm 8)) 4 state,
      observation (.branch .b 0x14) 2 checked], tail, rfl, by simp [wordCopyGate, List.cons.injEq, observation, traceMark, stackEvent, pc,
      checked, immediateState, ImmediateOp.regs],
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run), fields⟩

set_option maxRecDepth 12000 in
/-- Once the trailing-byte counter is zero, the actual next PC is the
record-loop increment. The byte loop performs no stores on this exit. -/
theorem encode_copy_tail_exit
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x4c1) (live : state.ms = none)
    (image : ImageLoaded base state.mem) (empty : state.regs.get .r9 = 0)
    (safe : canonical (base + 0x54b) = true)
    (f0 : allowed ⟨.fetch, base + 0x4c1, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x4c4, 6⟩ = true)
    (continues : ∀ next, next.rip = base + 0x54b → next.ms = none → next.mem = state.mem →
      next.regs = state.regs → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧ head = (byteCopyGate base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let checked := testedReg base 0x4c4 .r9 state
  let next := linkedBranchResult base 0x4ca 0x54b true checked
  have decision : Cc.e.eval checked.flags = true := by
    rw [tested_reg_eq, decide_eq_true_eq]
    exact empty
  have first := linked_test_reg
    (show imageDecode 0x4c1 = some (.binary .test .q (.reg .r9) (.reg .r9), 3) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  have second := linked_branch
    (show imageDecode 0x4c4 = some (.branch .e 0x81, 6) by decide +kernel)
    (state := checked) rfl image live decision
    (yes := 0x54b) (by decide +kernel) (fun _ => safe) f1
  obtain ⟨out, tail, run, fields⟩ := continues next rfl live rfl rfl rfl
  exact ⟨out, [observation (.binary .test .q (.reg .r9) (.reg .r9)) 3 state,
      observation (.branch .e 0x81) 6 checked], tail, rfl, by simp [byteCopyGate, List.cons.injEq, observation, traceMark, stackEvent, pc,
      checked, testedReg],
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run), fields⟩

end Rlp.X86_64
