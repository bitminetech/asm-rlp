import RlpProofs.X86_64.EncodeScalarSteps
import RlpProofs.X86_64.EncodeOuterStack

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline

def popped (base : Val) (offset width : Nat) (reg : GPR) (state : Cpu) : Cpu :=
  {state with
    regs := (state.regs.set .rsp (state.regs.get .rsp + 8)).set reg
      (state.mem.readSize .q (state.regs.get .rsp))
    rip := base + BitVec.ofNat 64 (offset + width)}

theorem pop_word_loaded {base : Val} {state : Cpu} {allowed : Access → Bool}
    {offset width : Nat} {reg : GPR}
    (decode : imageDecode offset = some (.pop reg, width))
    (pc : state.rip = base + BitVec.ofNat 64 offset)
    (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (different : reg ≠ .rsp)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true) :
    stepLoaded base allowed state = some (.pop reg, observation (.pop reg) width state,
      popped base offset width reg state) := by
  have sem : X86.step ⟨(Form.pop reg).operation, width⟩ state = popped base offset width reg state := by
    change X86.step ⟨.pop .q (.reg reg), width⟩ state = _
    rw [step_pop_reg .q reg live different.symm]
    simp [popped, pc, BitVec.add_assoc, BitVec.ofNat_add] <;> rfl
  have native := stepLoaded_of_image loaded pc decode live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, width⟩ && (allowed ⟨.read, state.regs.get .rsp, 8⟩ && true)) = true
      simp [fetch, read])
    (by rw [sem]; exact live)
  rwa [sem] at native

theorem ret_word_loaded {base returnAddress : Val} {state : Cpu} {allowed : Access → Bool}
    {offset : Nat}
    (decode : imageDecode offset = some (.ret, 1))
    (pc : state.rip = base + BitVec.ofNat 64 offset)
    (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (saved : state.mem.readSize .q (state.regs.get .rsp) = returnAddress)
    (safe : canonical returnAddress = true)
    (fetch : allowed ⟨.fetch, state.rip, 1⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true) :
    stepLoaded base allowed state = some (.ret, observation .ret 1 state,
      {state with regs := state.regs.set .rsp (state.regs.get .rsp + 8), rip := returnAddress}) := by
  have link : state.readMem .q (state.regs.get .rsp) = returnAddress := saved
  have sem : X86.step ⟨Form.ret.operation, 1⟩ state =
      {state with regs := state.regs.set .rsp (state.regs.get .rsp + 8), rip := returnAddress} := by
    change X86.step ⟨.ret, 1⟩ state = _
    rw [step_ret_taken live (by rwa [link]), link]
    rfl
  have actual := stepLoaded_of_image loaded pc decode live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 1⟩ && (allowed ⟨.read, state.regs.get .rsp, 8⟩ && true)) = true
      simp [fetch, read])
    (by rw [sem]; exact live)
  rwa [sem] at actual

@[simp] private theorem popped_mem (base : Val) (o w : Nat) (r : GPR) (s : Cpu) :
    (popped base o w r s).mem = s.mem := rfl

@[simp] private theorem popped_live (base : Val) (o w : Nat) (r : GPR) (s : Cpu) :
    (popped base o w r s).ms = s.ms := rfl

@[simp] private theorem popped_rip (base : Val) (o w : Nat) (r : GPR) (s : Cpu) :
    (popped base o w r s).rip = base + BitVec.ofNat 64 (o + w) := rfl

private theorem popped_sp (base : Val) (off width : Nat) (reg : GPR) (state : Cpu) (different : reg ≠ .rsp) :
    (popped base off width reg state).regs.get .rsp = state.regs.get .rsp + 8 := by
  simp [popped, Regs.get_set_ne, Regs.get_set_same, different]

private theorem popped_reg (base : Val) (off width : Nat) (reg : GPR) (state : Cpu) :
    (popped base off width reg state).regs.get reg = state.mem.readSize .q (state.regs.get .rsp) := by
  simp [popped, Regs.get_set_same]

private theorem popped_kept (base : Val) (off width : Nat) (reg r : GPR) (state : Cpu)
    (stack : r ≠ .rsp) (keep : r ≠ reg) :
    (popped base off width reg state).regs.get r = state.regs.get r := by
  simp [popped, Regs.get_set_ne, stack.symm, keep.symm]

@[simp] private theorem encode_pop_accesses (state : Cpu) (width : Nat) (reg : GPR) :
    (Form.pop reg).accesses width state = [⟨.read, state.regs.get .rsp, 8⟩] := rfl

def encodeRestoreTrace (base sp : Val) : List Event :=
  stackEvent sp (traceMark base 0x563 4) ::
    ([(0x567,2,8), (0x569,2,16), (0x56b,2,24), (0x56d,2,32), (0x56f,1,40),
      (0x570,1,48), (0x571,1,56)] : List (Nat × Nat × Nat)).map
      (fun (off,width,delta) =>
        let cursor :=  sp + BitVec.ofNat 64 delta
        stackEvent cursor (traceMark base off width [⟨.read,cursor,8⟩]))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- The native encoder epilogue restores all six callee-saved registers
and returns through the saved external link. -/
theorem encode_restore
    {base ret : Val} {state before : Cpu} {allowed : Access → Bool} (tick : Nat)
    (pc : state.rip = base + 0x563) (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (safe : canonical ret = true)
    (stack : state.regs.get .rsp = before.regs.get .rsp - 56)
    (saved : ∀ (reg : GPR) (delta : Nat), (reg, delta) ∈ [(.r15, 8), (.r14, 16), (.r13, 24),
      (.r12, 32), (.rbp, 40), (.rbx, 48)] →
      state.mem.readSize .q (state.regs.get .rsp + BitVec.ofNat 64 delta) = before.regs.get reg)
    (link : state.mem.readSize .q (state.regs.get .rsp + 56) = ret)
    (fetch : ∀ row ∈ [(0x563, 4), (0x567, 2), (0x569, 2), (0x56b, 2), (0x56d, 2),
      (0x56f, 1), (0x570, 1), (0x571, 1)], allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : ∀ delta ∈ [8, 16, 24, 32, 40, 48, 56],
      allowed ⟨.read, state.regs.get .rsp + BitVec.ofNat 64 delta, 8⟩ = true) :
    ∃ out trace, trace = encodeRestoreTrace base (state.regs.get .rsp) ∧
      runUntilReturn base allowed sequential 8 0 tick state = some (out, trace) ∧
      out.rip = ret ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
      out.mem = state.mem ∧ out.ms = none ∧ out.flags.df = state.flags.df ∧
      (∀ r ∈ calleeSaved, out.regs.get r = before.regs.get r) ∧ out.regs.get .rax = state.regs.get .rax := by
  let sp := state.regs.get .rsp
  let aligned := immediateState base 0x567 .add .rsp 8 state
  let one := popped base 0x567 2 .r15 aligned
  let two := popped base 0x569 2 .r14 one
  let three := popped base 0x56b 2 .r13 two
  let four := popped base 0x56d 2 .r12 three
  let five := popped base 0x56f 1 .rbp four
  let six := popped base 0x570 1 .rbx five
  let out := { six with regs := six.regs.set .rsp (six.regs.get .rsp + 8), rip := ret }
  have s8 : aligned.regs.get .rsp = sp + 8 := by
    simp [aligned, immediateState, ImmediateOp.regs, Regs.get_set_same, sp]
  have s16 : one.regs.get .rsp = sp + 16 := by
    rw [show one.regs.get .rsp = aligned.regs.get .rsp + 8 from popped_sp _ _ _ _ _ (by decide), s8,
      BitVec.add_assoc]
    rfl
  have s24 : two.regs.get .rsp = sp + 24 := by
    rw [show two.regs.get .rsp = one.regs.get .rsp + 8 from popped_sp _ _ _ _ _ (by decide), s16,
      BitVec.add_assoc]
    rfl
  have s32 : three.regs.get .rsp = sp + 32 := by
    rw [show three.regs.get .rsp = two.regs.get .rsp + 8 from popped_sp _ _ _ _ _ (by decide), s24,
      BitVec.add_assoc]
    rfl
  have s40 : four.regs.get .rsp = sp + 40 := by
    rw [show four.regs.get .rsp = three.regs.get .rsp + 8 from popped_sp _ _ _ _ _ (by decide), s32,
      BitVec.add_assoc]
    rfl
  have s48 : five.regs.get .rsp = sp + 48 := by
    rw [show five.regs.get .rsp = four.regs.get .rsp + 8 from popped_sp _ _ _ _ _ (by decide), s40,
      BitVec.add_assoc]
    rfl
  have s56 : six.regs.get .rsp = sp + 56 := by
    rw [show six.regs.get .rsp = five.regs.get .rsp + 8 from popped_sp _ _ _ _ _ (by decide), s48,
      BitVec.add_assoc]
    rfl
  have alignStep := linked_imm (op := .add)
    (show imageDecode 0x563 = some (.binary .add .q (.reg .rsp) (.imm 8), 4) by decide +kernel)
    pc loaded live (pc.symm ▸ fetch (0x563, 4) (by simp))
  have a := pop_word_loaded (show imageDecode 0x567 = some (.pop .r15, 2) by decide +kernel)
    (state := aligned) (base := base) (by simp [aligned, immediateState])
    (by simpa only [aligned, one, two, three, four, five, aligned, popped_mem, immediateState] using loaded)
    (by simpa only [aligned, one, two, three, four, five, aligned, popped_live, immediateState] using live) (by decide) (fetch (0x567, 2) (by simp))
    (by rw [s8]; exact read 8 (by simp))
  have b := pop_word_loaded (show imageDecode 0x569 = some (.pop .r14, 2) by decide +kernel)
    (state := one) (base := base) (by simp [one, immediateState])
    (by simpa only [one, one, two, three, four, five, aligned, popped_mem, immediateState] using loaded)
    (by simpa only [one, one, two, three, four, five, aligned, popped_live, immediateState] using live) (by decide) (fetch (0x569, 2) (by simp))
    (by rw [s16]; exact read 16 (by simp))
  have c := pop_word_loaded (show imageDecode 0x56b = some (.pop .r13, 2) by decide +kernel)
    (state := two) (base := base) (by simp [two, immediateState])
    (by simpa only [two, one, two, three, four, five, aligned, popped_mem, immediateState] using loaded)
    (by simpa only [two, one, two, three, four, five, aligned, popped_live, immediateState] using live) (by decide) (fetch (0x56b, 2) (by simp))
    (by rw [s24]; exact read 24 (by simp))
  have d := pop_word_loaded (show imageDecode 0x56d = some (.pop .r12, 2) by decide +kernel)
    (state := three) (base := base) (by simp [three, immediateState])
    (by simpa only [three, one, two, three, four, five, aligned, popped_mem, immediateState] using loaded)
    (by simpa only [three, one, two, three, four, five, aligned, popped_live, immediateState] using live) (by decide) (fetch (0x56d, 2) (by simp))
    (by rw [s32]; exact read 32 (by simp))
  have e := pop_word_loaded (show imageDecode 0x56f = some (.pop .rbp, 1) by decide +kernel)
    (state := four) (base := base) (by simp [four, immediateState])
    (by simpa only [four, one, two, three, four, five, aligned, popped_mem, immediateState] using loaded)
    (by simpa only [four, one, two, three, four, five, aligned, popped_live, immediateState] using live) (by decide) (fetch (0x56f, 1) (by simp))
    (by rw [s40]; exact read 40 (by simp))
  have f := pop_word_loaded (show imageDecode 0x570 = some (.pop .rbx, 1) by decide +kernel)
    (state := five) (base := base) (by simp [five, immediateState])
    (by simpa only [five, one, two, three, four, five, aligned, popped_mem, immediateState] using loaded)
    (by simpa only [five, one, two, three, four, five, aligned, popped_live, immediateState] using live) (by decide) (fetch (0x570, 1) (by simp))
    (by rw [s48]; exact read 48 (by simp))
  have memSix : six.mem = state.mem := by
    simp only [six, five, four, three, two, one, popped_mem, aligned, immediateState]
  have linkRead : six.mem.readSize .q (six.regs.get .rsp) = ret := by
    rw [s56, memSix]
    exact link
  have lastPC : six.rip = base + BitVec.ofNat 64 0x571 := by simp [six]
  have lastImage : ImageLoaded base six.mem := memSix.symm ▸ loaded
  have lastLive : six.ms = none := by
    simpa only [six, one, two, three, four, five, aligned, popped_live, immediateState] using live
  have lastRead : allowed ⟨.read, six.regs.get .rsp, 8⟩ = true := by
    rw [s56]
    exact read 56 (by simp)
  have returned := ret_word_loaded (returnAddress := ret)
    (show imageDecode 0x571 = some (.ret, 1) by decide +kernel)
    lastPC lastImage lastLive linkRead safe (lastPC.symm ▸ fetch (0x571, 1) (by simp)) lastRead
  refine ⟨out, [observation (.binary .add .q (.reg .rsp) (.imm 8)) 4 state,
    observation (.pop .r15) 2 aligned, observation (.pop .r14) 2 one, observation (.pop .r13) 2 two,
    observation (.pop .r12) 2 three, observation (.pop .rbp) 1 four, observation (.pop .rbx) 1 five,
    observation .ret 1 six], ?_, ?_, rfl, ?_, memSix, lastLive, ?_, ?_, ?_⟩
  · simp [encodeRestoreTrace, observation, stackEvent, traceMark, pc, immediateState,
      ImmediateOp.regs, aligned, one, two, three, four, five, six, popped, Regs.get_set_same,
      BitVec.add_assoc, sp] <;> rfl
  · exact runUntilReturn_prepend alignStep (.inl (by decide))
      (runUntilReturn_prepend a (.inl (by decide))
        (runUntilReturn_prepend b (.inl (by decide))
          (runUntilReturn_prepend c (.inl (by decide))
            (runUntilReturn_prepend d (.inl (by decide))
              (runUntilReturn_prepend e (.inl (by decide))
                (runUntilReturn_prepend f (.inl (by decide)) (runUntilReturn_return returned)))))))
  · change (six.regs.set .rsp _).get .rsp = _
    rw [Regs.get_set_same, s56]
    change state.regs.get .rsp + 56 + 8 = _
    simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (before.regs.get .rsp + ·) (show -(56 : Val) + (56 + 8) = 8 by decide +kernel)
  · change (Flags.add .q (state.regs.get .rsp) 8 state.flags).df = _
    rfl
  · have read15 : one.regs.get .r15 = before.regs.get .r15 := by
      rw [show one.regs.get .r15 = aligned.mem.readSize .q (aligned.regs.get .rsp) from popped_reg .., s8]
      exact saved .r15 8 (by simp)
    have read14 : two.regs.get .r14 = before.regs.get .r14 := by
      rw [show two.regs.get .r14 = one.mem.readSize .q (one.regs.get .rsp) from popped_reg .., s16]
      simp only [one, popped_mem, aligned, immediateState]
      exact saved .r14 16 (by simp)
    have read13 : three.regs.get .r13 = before.regs.get .r13 := by
      rw [show three.regs.get .r13 = two.mem.readSize .q (two.regs.get .rsp) from popped_reg .., s24]
      simp only [two, one, popped_mem, aligned, immediateState]
      exact saved .r13 24 (by simp)
    have read12 : four.regs.get .r12 = before.regs.get .r12 := by
      rw [show four.regs.get .r12 = three.mem.readSize .q (three.regs.get .rsp) from popped_reg .., s32]
      simp only [three, two, one, popped_mem, aligned, immediateState]
      exact saved .r12 32 (by simp)
    have readP : five.regs.get .rbp = before.regs.get .rbp := by
      rw [show five.regs.get .rbp = four.mem.readSize .q (four.regs.get .rsp) from popped_reg .., s40]
      simp only [four, three, two, one, popped_mem, aligned, immediateState]
      exact saved .rbp 40 (by simp)
    have readB : six.regs.get .rbx = before.regs.get .rbx := by
      rw [show six.regs.get .rbx = five.mem.readSize .q (five.regs.get .rsp) from popped_reg .., s48]
      simp only [five, four, three, two, one, popped_mem, aligned, immediateState]
      exact saved .rbx 48 (by simp)
    intro r member
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change (six.regs.set .rsp _).get _ = _
      rw [Regs.get_set_ne _ _ _ _ (by decide)]
    · exact readB
    · change (popped base 0x570 1 .rbx five).regs.get .rbp = _
      rw [popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      exact readP
    · change (popped base 0x570 1 .rbx five).regs.get .r12 = _
      rw [popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      change (popped base 0x56f 1 .rbp four).regs.get .r12 = _
      rw [popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      exact read12
    · change (popped base 0x570 1 .rbx five).regs.get .r13 = _
      rw [popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      change (popped base 0x56f 1 .rbp four).regs.get .r13 = _
      rw [popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      change (popped base 0x56d 2 .r12 three).regs.get .r13 = _
      rw [popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      exact read13
    · have eq : six.regs.get .r14 = two.regs.get .r14 := by
        simp only [six, five, four, three]
        rw [popped_kept _ _ _ _ _ _ (by decide) (by decide),
          popped_kept _ _ _ _ _ _ (by decide) (by decide),
          popped_kept _ _ _ _ _ _ (by decide) (by decide),
          popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      exact eq.trans read14
    · have eq : six.regs.get .r15 = one.regs.get .r15 := by
        simp only [six, five, four, three, two]
        rw [popped_kept _ _ _ _ _ _ (by decide) (by decide),
          popped_kept _ _ _ _ _ _ (by decide) (by decide),
          popped_kept _ _ _ _ _ _ (by decide) (by decide),
          popped_kept _ _ _ _ _ _ (by decide) (by decide),
          popped_kept _ _ _ _ _ _ (by decide) (by decide)]
      exact eq.trans read15
  · change (six.regs.set .rsp _).get .rax = _
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    simp only [six, five, four, three, two, one]
    repeat rw [popped_kept _ _ _ _ _ _ (by decide) (by decide)]
    change (state.regs.set .rsp _).get .rax = _
    rw [Regs.get_set_ne _ _ _ _ (by decide)]

end Rlp.X86_64
