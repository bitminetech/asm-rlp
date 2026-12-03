import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86

def encodeStatusShape (base : Val) : List Event := [traceMark base 0x3bf 3, traceMark base 0x3c2 6]

set_option maxRecDepth 12000 in
/-- A failed measurement branches to the encoder's real epilogue with its
error status intact. Success enters the actual output-capacity test. -/
theorem encode_measure_status
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x3bf) (live : state.ms = none)
    (image : ImageLoaded base state.mem) (safe : canonical (base + 0x563) = true)
    (f0 : allowed ⟨.fetch, base + 0x3bf, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x3c2, 6⟩ = true)
    (continues : ∀ next, next.rip = (if state.regs.get .rax = 0 then base + 0x3c8 else base + 0x563) →
      next.ms = none → next.mem = state.mem → next.regs = state.regs → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧
      head = (encodeStatusShape base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let checked := testedReg base 0x3c2 .rax state
  let take := decide (state.regs.get .rax ≠ 0)
  let next := linkedBranchResult base 0x3c8 0x563 take checked
  have branch : next.rip = (if state.regs.get .rax = 0 then base + 0x3c8 else base + 0x563) := by
    simp [next, linkedBranchResult, take]
    split <;> rfl
  have first := linked_test_reg
    (show imageDecode 0x3bf = some (.binary .test .q (.reg .rax) (.reg .rax), 3) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  have second := linked_branch
    (show imageDecode 0x3c2 = some (.branch .ne 0x19b, 6) by decide +kernel)
    (state := checked) rfl image live (tested_reg_ne base 0x3c2 .rax state)
    (yes := 0x563) (by decide +kernel) (fun _ => safe) f1
  obtain ⟨out, tail, run, fields⟩ := continues next branch live rfl rfl rfl
  exact ⟨out, [observation (.binary .test .q (.reg .rax) (.reg .rax)) 3 state,
      observation (.branch .ne 0x19b) 6 checked], tail, rfl,
    by simp [encodeStatusShape, traceMark, stackEvent, observation, pc, checked, testedReg],
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run), fields⟩

end Rlp.X86_64
