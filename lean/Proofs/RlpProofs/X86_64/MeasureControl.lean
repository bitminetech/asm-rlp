import RlpProofs.X86_64.ScheduledTransfer

namespace Rlp.X86_64

open X86

def targetRip (state : Cpu) (length : Nat) (form : Form) : Val :=
  let after := state.rip + BitVec.ofNat 64 length
  match form with
  | .branch cc relative => if cc.eval state.flags then after + relative else after
  | .jump relative | .call relative => after + relative
  | .ret => state.mem.readSize .q (state.regs.get .rsp)
  | _ => after

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
/-- The scalar forms' non-faulting successors follow their real relative edges. -/
theorem step_rip_of_retiring (state : Cpu) (form : Form) (length : Nat)
    (live : state.stopped = false)
    (retiring : (X86.step ⟨form.operation, length⟩ state).stopped = false) :
    (X86.step ⟨form.operation, length⟩ state).rip = targetRip state length form := by
  have locking : form.operation.lockIllegal = false :=
    @lock_allowed state (X86.step ⟨form.operation, length⟩ state) ⟨form.operation, length⟩
      live retiring (Eq.refl _)
  have stoppedHalt (err : MsErr) : (state.halt err).stopped = true := by
    cases h : state.ms <;> simp [Cpu.halt, Cpu.stopped, h]
  cases form <;> simp only [Form.operation] at locking
  all_goals dsimp only [Form.operation, targetRip] at retiring ⊢
  all_goals simp only [X86.step, live, locking, Bool.false_eq_true, if_false] at retiring ⊢
  all_goals try simp only [Cpu.setRip_rip, Cpu.setRipChecked, bitScanStep, Cpu.readMem] at retiring ⊢
  all_goals repeat' first
    | rfl
    | simp_all only [if_pos, if_neg, if_false, stoppedHalt, Bool.true_eq_false, Bool.false_eq_true]
    | split at retiring ⊢
    | split


end Rlp.X86_64
