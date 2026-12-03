import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86

def advanceShape (base : Val) : List Event := [traceMark base 0x54b 3, traceMark base 0x54e 5]

/-- Move to the next record in the actual linked forward writer. -/
theorem encode_advance
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick index : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x54b) (live : state.ms = none)
    (image : ImageLoaded base state.mem) (i : state.regs.get .r15 = BitVec.ofNat 64 index)
    (f0 : allowed ⟨.fetch, base + 0x54b, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x54e, 5⟩ = true)
    (safe : canonical (base + 0x41b) = true)
    (continues : ∀ next, next.rip = base + 0x41b → next.ms = none → next.mem = state.mem →
      next.regs.get .r15 = BitVec.ofNat 64 (index+1) →
      (∀ r, r ≠ .r15 → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick+2) next = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length = 2 ∧ head = (advanceShape base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel+2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let incremented := countState base 0x54e true .r15 state
  let next : Cpu := {incremented with rip := base + 0x41b}
  have a := linked_count
    (show imageDecode 0x54b = some (.count true .q (.reg .r15), 3) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  have b := linked_jump
    (show imageDecode 0x54e = some (.jump (-0x138), 5) by decide +kernel)
    (state := incremented) (yes := 0x41b) rfl image live (by decide +kernel) safe f1
  obtain ⟨out, tail, run, result⟩ := continues next rfl live rfl
    (by simp [next, incremented, countState, Regs.get_set_same, i, BitVec.ofNat_add])
    (by intro r other; simp [next, incremented, countState, Regs.get_set_ne, other.symm]) rfl
  exact ⟨out, [observation (.count true .q (.reg .r15)) 3 state,
    observation (.jump (-0x138)) 5 incremented], tail, rfl,
    by simp [advanceShape, traceMark, stackEvent, observation, pc, incremented, countState, Regs.get_set_ne],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide)) run), result⟩

end Rlp.X86_64
