import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeListCandidate

namespace Rlp.X86_64

open X86 Rlp.Reference

private def widthInBits : Ea := { index := some .rdx, scale := .s8 }

def listFitShape (base : Val) (guess payload : Nat) : List Event :=
  [traceMark base 0x50a 8, traceMark base 0x512 3,
   traceMark base 0x515 3 [] [BitVec.ofNat 64 payload, Value.trunc .b (BitVec.ofNat 64 (8*guess))],
   traceMark base 0x518 3, traceMark base 0x51b 2]

def listGuessNextShape (base : Val) : List Event := [traceMark base 0x51d 3, traceMark base 0x520 2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
/-- The native list-width test uses a masked shift smaller than 64 bits.
Its zero test is exactly the next reference search condition. -/
theorem encode_list_candidate_fit
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick guess payload : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x50a) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (width : state.regs.get .rdx = BitVec.ofNat 64 guess) (widthFit : guess < 8)
    (length : state.regs.get .r8 = BitVec.ofNat 64 payload) (payloadFit : payload < wordLimit)
    (safe : canonical (base + 0x522) = true)
    (fetch : ∀ row ∈ [(0x50a, 8), (0x512, 3), (0x515, 3), (0x518, 3), (0x51b, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (continues : ∀ next, next.rip = (if payload < 256^guess then base + 0x522 else base + 0x51d) →
      next.ms = none → next.mem = state.mem → (∀ r, r ≠ .rcx → r ≠ .rax → next.regs.get r = state.regs.get r) →
      next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 5) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 5 ∧ head = (listFitShape base guess payload).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 5) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let scaled := leaReg base 0x512 .q .rcx (BitVec.ofNat 64 (8 * guess)) state
  let moved := linkedRegMove base 0x515 .rax .r8 scaled
  let shifted := shiftedCl base 0x518 moved
  let tested := testedReg base 0x51b .rax shifted
  let stop := decide (payload < 256^guess)
  let next := linkedBranchResult base 0x51d 0x522 stop tested
  have addr : ∀ ip, widthInBits.offset state ip = BitVec.ofNat 64 (8 * guess) := by
    intro ip
    simp [widthInBits, Ea.offset, width, Scale.toVal, BitVec.ofNat_mul, BitVec.mul_comm]
  have count : (moved.regs.get .rcx).toNat = 8 * guess := by
    simp [moved, linkedRegMove, scaled, leaReg, Regs.get_set_same, Regs.get_set_ne,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * guess < 2^64)]
  have cl : Flags.shiftCount .q ((moved.getReg .b .rcx).setWidth 8) = 8 * guess := by
    rw [cl_count_of_small moved (by rw [count]; omega), count]
  have data : moved.regs.get .rax = BitVec.ofNat 64 payload := by
    simp [moved, linkedRegMove, scaled, leaReg, Regs.get_set_same, Regs.get_set_ne, length]
  have acc : shifted.regs.get .rax = BitVec.ofNat 64 payload >>> (8 * guess) := by
    simp only [shifted, shiftedCl, cl]
    split <;> rename_i test <;> simp [test, data, shiftedReg, Regs.get_set_same]
  have accurate : (shifted.regs.get .rax).toNat = payload / 256^guess := by
    rw [acc, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show payload < 2^64 from payloadFit),
      Nat.shiftRight_eq_div_pow]
    exact congrArg (payload / ·) (Nat.pow_mul 2 8 guess)
  have cond : Cc.e.eval tested.flags = stop := by
    rw [tested_reg_eq]
    have condition : shifted.regs.get .rax = 0#64 ↔ payload < 256^guess := by
      constructor
      · intro empty
        have z := congrArg BitVec.toNat empty
        rw [accurate] at z
        exact Nat.div_eq_zero_iff.mp z |>.resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))
      · intro small
        apply BitVec.eq_of_toNat_eq
        rw [accurate, Nat.div_eq_of_lt small]
        rfl
    simp [stop, condition]
  have checkedPC : shifted.rip = base + 0x518 := by
    simp only [shifted, shiftedCl]
    split <;> rfl
  have checkedLive : shifted.ms = none := by
    simp only [shifted, shiftedCl]
    split <;> exact live
  have checkedMem : shifted.mem = state.mem := by
    simp only [shifted, shiftedCl]
    split <;> rfl
  have loaded : ImageLoaded base shifted.mem := checkedMem.symm ▸ image
  have a := linked_lea
    (show imageDecode 0x50a = some (.address .q .rcx widthInBits, 8) by decide +kernel)
    pc image live rfl (addr _) (pc.symm ▸ fetch (0x50a, 8) (by simp))
  have b := linked_move_reg (show imageDecode 0x512 = some (.move .q (.reg .rax) (.reg .r8), 3) by decide +kernel)
    (state := scaled) rfl image live (fetch (0x512, 3) (by simp))
  have c := linked_shr_cl (show imageDecode 0x515 = some (.shift .shr .q (.reg .rax) .cl, 3) by decide +kernel)
    (state := moved) rfl image live (fetch (0x515, 3) (by simp))
  have d := linked_test_reg
    (show imageDecode 0x518 = some (.binary .test .q (.reg .rax) (.reg .rax), 3) by decide +kernel)
    checkedPC loaded checkedLive (checkedPC.symm ▸ fetch (0x518, 3) (by simp))
  have e := linked_branch (show imageDecode 0x51b = some (.branch .e 5, 2) by decide +kernel)
    (state := tested) rfl loaded checkedLive cond (yes := 0x522) (by decide +kernel) (fun _ => safe)
    (fetch (0x51b, 2) (by simp))
  have endpoint : next.rip = (if payload < 256^guess then base + 0x522 else base + 0x51d) := by
    simp [next, linkedBranchResult, stop]
    split <;> rfl
  obtain ⟨out, tail, run, fields⟩ := continues next endpoint checkedLive checkedMem
    (by
      intro r counter acc
      change shifted.regs.get r = _
      simp only [shifted, shiftedCl]
      split <;> simp [moved, linkedRegMove, scaled, leaReg, shiftedReg, Regs.get_set_ne, counter.symm, acc.symm])
    (by
      change (Flags.logic .q (shifted.regs.get .rax) _ shifted.flags).df = _
      simp only [Flags.logic, Flags.fromResult, shifted, shiftedCl]
      split
      · rfl
      · unfold shiftedReg Flags.shiftFlags
        rfl)
  exact ⟨out, [observation (.address .q .rcx widthInBits) 8 state,
    observation (.move .q (.reg .rax) (.reg .r8)) 3 scaled,
    observation (.shift .shr .q (.reg .rax) .cl) 3 moved,
    observation (.binary .test .q (.reg .rax) (.reg .rax)) 3 shifted,
    observation (.branch .e 5) 2 tested], tail, rfl,
    by
      have count : moved.regs.get .rcx = BitVec.ofNat 64 (8*guess) := by
        simp [moved, linkedRegMove, scaled, leaReg, Regs.get_set_same, Regs.get_set_ne]
      have stack : shifted.regs.get .rsp = state.regs.get .rsp := by
        simp only [shifted, shiftedCl]
        split <;> simp [moved, linkedRegMove, scaled, leaReg, shiftedReg, Regs.get_set_ne]
      have p (n : Val) : moved.readOperand .q n (.reg .rax) = BitVec.ofNat 64 payload := by
        simp [Cpu.readOperand, Cpu.getReg, data]
      simp [listFitShape, traceMark, stackEvent, observation, pc, p, Cpu.getReg, count, checkedPC, stack,
        tested, testedReg, moved, linkedRegMove, scaled, leaReg, Regs.get_set_ne, Cpu.readOperand, Cpu.getReg,
        Regs.get_set_same, length],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide))
          (runUntilReturn_prepend d (.inl (by decide))
            (runUntilReturn_prepend e (.inl (by decide)) run)))), fields⟩

set_option maxRecDepth 12000 in
/-- Advance to the next width guess using the linked increment and jump. -/
theorem encode_list_guess_next
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x51d) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (safe : canonical (base + 0x4fa) = true)
    (f0 : allowed ⟨.fetch, base + 0x51d, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x520, 2⟩ = true)
    (continues : ∀ next, next.rip = base + 0x4fa → next.ms = none → next.mem = state.mem →
      next.regs.get .rdx = state.regs.get .rdx + 1 →
      (∀ r, r ≠ .rdx → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧
      head = (listGuessNextShape base).map (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let inc := countState base 0x520 true .rdx state
  let next := {inc with rip := base + 0x4fa}
  let delta := BitVec.ofInt 64 (-40)
  have a := linked_count (show imageDecode 0x51d = some (.count true .q (.reg .rdx), 3) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  have b := linked_jump (show imageDecode 0x520 = some (.jump delta, 2) by decide +kernel)
    (state := inc) rfl image live (yes := 0x4fa) (by decide +kernel) safe f1
  obtain ⟨out, tail, run, fields⟩ := continues next rfl live rfl
    (by simp [next, inc, countState, Regs.get_set_same])
    (by intro r kept; simp [next, inc, countState, Regs.get_set_ne, kept.symm]) rfl
  exact ⟨out, [observation (.count true .q (.reg .rdx)) 3 state, observation (.jump delta) 2 inc],
    tail, rfl,
    by simp [listGuessNextShape, traceMark, stackEvent, observation, pc, inc, countState, Regs.get_set_ne],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide)) run), fields⟩

end Rlp.X86_64
