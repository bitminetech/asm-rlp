import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Rlp.Reference

inductive EncoderExit
  | success | capacity | overflow

def EncoderExit.offset : EncoderExit → Nat
  | .success => 0x553
  | .capacity => 0x557
  | .overflow => 0x55e

def EncoderExit.value : EncoderExit → Val
  | .success => 0
  | .capacity => 1
  | .overflow => 7

def encodeFinalShape (base : Val) : EncoderExit → List Event
  | .success => [traceMark base 0x553 2, traceMark base 0x555 2]
  | .capacity => [traceMark base 0x557 5, traceMark base 0x55c 2]
  | .overflow => [traceMark base 0x55e 5]

set_option maxRecDepth 12000 in
/-- The three native encoder status blocks set their actual public RAX value
before reaching the ABI-restoring epilogue. -/
theorem encode_final_status (exit : EncoderExit)
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + BitVec.ofNat 64 exit.offset) (live : state.ms = none)
    (image : ImageLoaded base state.mem) (safe : canonical (base + 0x563) = true)
    (fetch : ∀ row ∈ [(0x553, 2), (0x555, 2), (0x557, 5), (0x55c, 2), (0x55e, 5)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (continues : ∀ next steps, steps ≤ 2 → next.rip = base + 0x563 → next.ms = none → next.mem = state.mem →
      next.regs.get .rax = exit.value → (∀ r, r ≠ .rax → next.regs.get r = state.regs.get r) →
      next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + steps) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length ≤ 2 ∧ head = (encodeFinalShape base exit).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  cases exit
  case success =>
    let zero := zeroedReg base 0x555 .rax state
    let next := {zero with rip := base + 0x563}
    have a := linked_zero_reg
      (show imageDecode 0x553 = some (.binary .xor .d (.reg .rax) (.reg .rax), 2) by decide +kernel)
      pc image live (pc.symm ▸ fetch (0x553, 2) (by simp))
    have b := linked_jump (show imageDecode 0x555 = some (.jump 0xc, 2) by decide +kernel)
      (state := zero) rfl image live (yes := 0x563) (by decide +kernel) safe (fetch (0x555, 2) (by simp))
    obtain ⟨out, tail, run, fields⟩ := continues next 2 (by decide) rfl live rfl
      (by simp [next, zero, zeroedReg, Regs.get_set_same, EncoderExit.value])
      (by intro r other; simp [next, zero, zeroedReg, Regs.get_set_ne, other.symm]) rfl
    exact ⟨out, [observation (.binary .xor .d (.reg .rax) (.reg .rax)) 2 state,
      observation (.jump 0xc) 2 zero], tail, by simp,
      by simp [encodeFinalShape, traceMark, stackEvent, observation, pc, EncoderExit.offset, zero, zeroedReg, Regs.get_set_ne],
      runUntilReturn_prepend a (.inl (by decide))
        (runUntilReturn_prepend b (.inl (by decide)) run), fields⟩
  case capacity =>
    let tagged := movedConstant base 0x55c .d .rax 1 state
    let next := {tagged with rip := base + 0x563}
    have a := linked_constant
      (show imageDecode 0x557 = some (.move .d (.reg .rax) (.imm 1), 5) by decide +kernel)
      pc image live (pc.symm ▸ fetch (0x557, 5) (by simp))
    have b := linked_jump (show imageDecode 0x55c = some (.jump 5, 2) by decide +kernel)
      (state := tagged) rfl image live (yes := 0x563) (by decide +kernel) safe (fetch (0x55c, 2) (by simp))
    obtain ⟨out, tail, run, fields⟩ := continues next 2 (by decide) rfl live rfl
      (by simp [next, tagged, movedConstant, Regs.get_set_same, EncoderExit.value, Value.writeView, Value.trunc, Size.mask])
      (by intro r other; simp [next, tagged, movedConstant, Regs.get_set_ne, other.symm]) rfl
    exact ⟨out, [observation (.move .d (.reg .rax) (.imm 1)) 5 state, observation (.jump 5) 2 tagged],
      tail, by simp, by simp [encodeFinalShape, traceMark, stackEvent, observation, pc, EncoderExit.offset,
        tagged, movedConstant, Regs.get_set_ne], runUntilReturn_prepend a (.inl (by decide))
        (runUntilReturn_prepend b (.inl (by decide)) run), fields⟩
  case overflow =>
    let tagged := movedConstant base 0x563 .d .rax 7 state
    have a := linked_constant
      (show imageDecode 0x55e = some (.move .d (.reg .rax) (.imm 7), 5) by decide +kernel)
      pc image live (pc.symm ▸ fetch (0x55e, 5) (by simp))
    obtain ⟨out, tail, run, fields⟩ := continues tagged 1 (by decide) rfl live rfl
      (by simp [tagged, movedConstant, Regs.get_set_same, EncoderExit.value, Value.writeView, Value.trunc, Size.mask])
      (by intro r other; simp [tagged, movedConstant, Regs.get_set_ne, other.symm]) rfl
    exact ⟨out, [observation (.move .d (.reg .rax) (.imm 7)) 5 state], tail, by simp, by simp [encodeFinalShape, traceMark, stackEvent, observation, pc, EncoderExit.offset],
      runUntilReturn_moreFuel _ _ _ (runUntilReturn_prepend a (.inl (by decide)) run) 1, fields⟩

end Rlp.X86_64
