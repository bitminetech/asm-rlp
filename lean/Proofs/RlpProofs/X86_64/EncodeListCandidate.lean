import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Rlp.Reference

def listWidthStartShape (base : Val) : List Event := [traceMark base 0x4f5 5]

def listCandidateShape (base : Val) : List Event :=
  [traceMark base 0x4fa 3, traceMark base 0x4fd 4, traceMark base 0x501 3, traceMark base 0x504 4,
   traceMark base 0x508 2]

set_option maxRecDepth 12000 in
/-- Initialize the native inverse-list-header width search to one digit. -/
theorem encode_list_width_start
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x4f5) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (f0 : allowed ⟨.fetch, base + 0x4f5, 5⟩ = true)
    (continues : ∀ next, next.rip = base + 0x4fa → next.ms = none → next.mem = state.mem →
      next.regs.get .rdx = 1 → (∀ r, r ≠ .rdx → next.regs.get r = state.regs.get r) →
      next.flags = state.flags →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 1) next = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length = 1 ∧ head = (listWidthStartShape base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 1) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let next := movedConstant base 0x4fa .d .rdx 1 state
  have step := linked_constant
    (show imageDecode 0x4f5 = some (.move .d (.reg .rdx) (.imm 1), 5) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  obtain ⟨out, tail, run, fields⟩ := continues next rfl live rfl
    (by simp [next, movedConstant, Regs.get_set_same, Value.writeView, Value.trunc, Size.mask])
    (by intro r kept; simp [next, movedConstant, Regs.get_set_ne, kept.symm]) rfl
  exact ⟨out, [observation (.move .d (.reg .rdx) (.imm 1)) 5 state], tail, rfl,
    by simp [listWidthStartShape, traceMark, stackEvent, observation, pc],
    runUntilReturn_prepend step (.inl (by decide)) run, fields⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1100000 in
/-- Compute the candidate list payload total-1-guess in the live native R8.
An eight-digit candidate exits immediately, before an x86 count-64 shift. -/
theorem encode_list_candidate
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick guess total : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x4fa) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (size : state.regs.get .r9 = BitVec.ofNat 64 total) (width : state.regs.get .rdx = BitVec.ofNat 64 guess)
    (totalBound : 56 < total) (guessed : guess ≤ 8)
    (safe : canonical (base + 0x522) = true)
    (fetch : ∀ row ∈ [(0x4fa, 3), (0x4fd, 4), (0x501, 3), (0x504, 4), (0x508, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (continues : ∀ next, next.rip = (if guess = 8 then base + 0x522 else base + 0x50a) →
      next.ms = none → next.mem = state.mem →
      next.regs.get .r8 = BitVec.ofNat 64 (total - 1 - guess) →
      (∀ r, r ≠ .r8 → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 5) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 5 ∧ head = (listCandidateShape base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 5) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let moved := linkedRegMove base 0x4fd .r8 .r9 state
  let single := immediateState base 0x501 .sub .r8 1 moved
  let reduced := subtractedReg base 0x504 .r8 .rdx single
  let tested := immediateState base 0x508 .cmp .rdx 8 reduced
  let taken := decide (guess = 8)
  let next := linkedBranchResult base 0x50a 0x522 taken tested
  have first : moved.regs.get .r8 = BitVec.ofNat 64 total := by
    simp [moved, linkedRegMove, Regs.get_set_same, size]
  have subtractOne : single.regs.get .r8 = BitVec.ofNat 64 (total - 1) := by
    simp only [single, immediateState, ImmediateOp.regs, Regs.get_set_same, first]
    exact BitVec.ofNat_sub_ofNat_of_le total 1 (by decide) (by omega)
  have remaining : reduced.regs.get .r8 = BitVec.ofNat 64 (total - 1 - guess) := by
    have w : single.regs.get .rdx = BitVec.ofNat 64 guess := by
      simp [single, immediateState, ImmediateOp.regs, moved, linkedRegMove, Regs.get_set_ne, width]
    simp only [reduced, subtractedReg, Regs.get_set_same, subtractOne, w]
    exact BitVec.ofNat_sub_ofNat_of_le (total - 1) guess (by omega) (by omega)
  have storedGuess : reduced.regs.get .rdx = BitVec.ofNat 64 guess := by
    simp [reduced, subtractedReg, single, immediateState, ImmediateOp.regs, moved, linkedRegMove,
      Regs.get_set_ne, width]
  have branch : Cc.e.eval tested.flags = taken := by
    change Cc.e.eval (Flags.sub .q (reduced.regs.get .rdx) 8 reduced.flags) = _
    rw [flags_cmp_eq, storedGuess]
    have eq : (BitVec.ofNat 64 guess = 8#64) ↔ guess = 8 := by
      constructor
      · intro same
        have val := congrArg BitVec.toNat same
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : guess < 2^64)] at val
        exact val
      · rintro rfl
        rfl
    simp [taken, eq]
  have endpoint : next.rip = (if guess = 8 then base + 0x522 else base + 0x50a) := by
    simp [next, linkedBranchResult, taken]
    split <;> rfl
  have a := linked_move_reg
    (show imageDecode 0x4fa = some (.move .q (.reg .r8) (.reg .r9), 3) by decide +kernel)
    pc image live (pc.symm ▸ fetch (0x4fa, 3) (by simp))
  have b := linked_imm (op := .sub)
    (show imageDecode 0x4fd = some (.binary .sub .q (.reg .r8) (.imm 1), 4) by decide +kernel)
    (state := moved) rfl image live (fetch (0x4fd, 4) (by simp))
  have c := linked_sub_regs
    (show imageDecode 0x501 = some (.binary .sub .q (.reg .r8) (.reg .rdx), 3) by decide +kernel)
    (state := single) rfl image live (fetch (0x501, 3) (by simp))
  have d := linked_imm (op := .cmp)
    (show imageDecode 0x504 = some (.binary .cmp .q (.reg .rdx) (.imm 8), 4) by decide +kernel)
    (state := reduced) rfl image live (fetch (0x504, 4) (by simp))
  have e := linked_branch
    (show imageDecode 0x508 = some (.branch .e 0x18, 2) by decide +kernel)
    (state := tested) rfl image live branch (yes := 0x522) (by decide +kernel) (fun _ => safe)
    (fetch (0x508, 2) (by simp))
  obtain ⟨out, tail, run, fields⟩ := continues next endpoint live rfl remaining
    (by
      intro r kept
      simp [next, linkedBranchResult, tested, immediateState, ImmediateOp.regs, reduced, subtractedReg,
        single, moved, linkedRegMove, Regs.get_set_ne, kept.symm])
    rfl
  exact ⟨out, [observation (.move .q (.reg .r8) (.reg .r9)) 3 state,
    observation (.binary .sub .q (.reg .r8) (.imm 1)) 4 moved,
    observation (.binary .sub .q (.reg .r8) (.reg .rdx)) 3 single,
    observation (.binary .cmp .q (.reg .rdx) (.imm 8)) 4 reduced,
    observation (.branch .e 0x18) 2 tested], tail, rfl,
    by simp [listCandidateShape, traceMark, stackEvent, observation, pc, moved, single, reduced, tested,
      linkedRegMove, immediateState, ImmediateOp.regs, subtractedReg, Regs.get_set_ne],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide))
          (runUntilReturn_prepend d (.inl (by decide))
            (runUntilReturn_prepend e (.inl (by decide)) run)))), fields⟩

end Rlp.X86_64
