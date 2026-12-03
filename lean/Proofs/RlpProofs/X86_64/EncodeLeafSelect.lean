import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86

def leafSelectShape (base : Val) : List Event := [traceMark base 0x45e 4, traceMark base 0x462 2]

set_option maxRecDepth 12000 in
theorem encode_leaf_select
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x45e) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (safe : canonical (base + 0x473) = true)
    (f0 : allowed ⟨.fetch, base + 0x45e, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x462, 2⟩ = true)
    (continues : ∀ next, next.rip = (if 56 ≤ (state.regs.get .r9).toNat then base + 0x473 else base + 0x464) →
      next.ms = none → next.mem = state.mem → next.regs = state.regs → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧
      head = (leafSelectShape base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let checked := immediateState base 0x462 .cmp .r9 56 state
  let take := decide (56 ≤ (state.regs.get .r9).toNat)
  let next := linkedBranchResult base 0x464 0x473 take checked
  have verdict : Cc.ae.eval checked.flags = take := by
    change (! (Cc.b.eval checked.flags)) = _
    rw [immediate_cmp_b]
    change (!decide ((state.regs.get .r9).toNat < 56)) = _
    by_cases long : 56 ≤ (state.regs.get .r9).toNat
    · simp [take, long, Nat.not_lt.mpr long]
    · simp [take, long, Nat.lt_of_not_ge long]
  have reach : next.rip = (if 56 ≤ (state.regs.get .r9).toNat then base + 0x473 else base + 0x464) := by
    simp [next, linkedBranchResult, take]
    split <;> rfl
  have a := linked_imm (op := .cmp)
    (show imageDecode 0x45e = some (.binary .cmp .q (.reg .r9) (.imm 56), 4) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  have b := linked_branch (show imageDecode 0x462 = some (.branch .ae 0xf, 2) by decide +kernel)
    (state := checked) rfl image live verdict (yes := 0x473) (by decide +kernel) (fun _ => safe) f1
  obtain ⟨out, tail, run, fields⟩ := continues next reach live rfl rfl rfl
  exact ⟨out, [observation (.binary .cmp .q (.reg .r9) (.imm 56)) 4 state,
    observation (.branch .ae 0xf) 2 checked], tail, rfl,
    by simp [leafSelectShape, observation, traceMark, stackEvent, pc, checked, immediateState, ImmediateOp.regs],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide)) run), fields⟩

end Rlp.X86_64
