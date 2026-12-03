import RlpProofs.X86_64.Schedule

namespace Rlp.X86_64

open X86

private def notDestination (r : GPR) : Operand → Bool
  | .reg dst _ => decide (dst ≠ r)
  | _ => true

/-- A conservative check for whether a scalar instruction can write a GPR. -/
def Form.keepsRegister (form : Form) (r : GPR) : Bool :=
  match form with
  | .move _ dst _ | .binary _ _ dst _ | .count _ _ dst | .shift _ _ dst _ => notDestination r dst
  | .zeroByte _ dst _ | .address _ dst _ | .scan _ dst _ | .conditionalMove _ _ dst _ =>
    decide (dst ≠ r)
  | .pop dst => decide (dst ≠ r ∧ .rsp ≠ r)
  | .push _ | .call _ | .ret => decide (GPR.rsp ≠ r)
  | .jump _ | .branch _ _ => true

private theorem setReg_frame (state : Cpu) {dst r : GPR} (different : dst ≠ r)
    (size : Size) (value : Val) (highByte : Bool) :
    (state.setReg size dst value highByte).regs.get r = state.regs.get r :=
  Regs.get_set_ne _ _ _ _ different

private theorem writeOperand_frame (state : Cpu) (r : GPR) (size : Size)
    (next : Val) (dst : Operand) (value : Val) (keep : notDestination r dst = true) :
    (state.writeOperand size next dst value).regs.get r = state.regs.get r := by
  cases dst with
  | reg dst high =>
    exact setReg_frame state (decide_eq_true_eq.mp keep) size value high
  | mem ea => rfl
  | imm value =>
    change (state.halt _).regs.get r = state.regs.get r
    cases h : state.ms <;> simp [Cpu.halt, h]

private theorem halt_regs (state : Cpu) (reason : MsErr) : (state.halt reason).regs = state.regs := by
  cases h : state.ms <;> simp [Cpu.halt, h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
/-- A decoded scalar operation preserves registers outside its destinations. -/
theorem step_keeps_register {state : Cpu} {form : Form} {length : Nat} {r : GPR}
    (live : state.stopped = false) (locking : form.operation.lockIllegal = false)
    (keep : form.keepsRegister r = true) :
    (X86.step ⟨form.operation, length⟩ state).regs.get r = state.regs.get r := by
  cases form <;> dsimp only [Form.operation, Form.keepsRegister] at locking keep ⊢
  all_goals simp only [X86.step, live, locking, Bool.false_eq_true, if_false]
  all_goals try simp only [Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags_regs, Cpu.push,
    Cpu.popValue, bitScanStep, Cpu.undefBit, Cpu.writeMem_regs, halt_regs]
  all_goals repeat' first
    | rfl
    | exact writeOperand_frame _ _ _ _ _ _ keep
    | apply setReg_frame; exact decide_eq_true_eq.mp keep
    | simp only [Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags_regs, Cpu.push,
        Cpu.popValue, bitScanStep, Cpu.undefBit, Cpu.writeMem_regs, halt_regs]
    | split
  case pop dst =>
    have different : dst ≠ r ∧ .rsp ≠ r := decide_eq_true_eq.mp keep
    rw [writeOperand_frame _ _ _ _ _ _ (by exact decide_eq_true_eq.mpr different.1)]
    exact setReg_frame state different.2 _ _ _

private theorem halt_flags (state : Cpu) (reason : MsErr) :
    (state.halt reason).flags = state.flags := by
  cases h : state.ms <;> simp [Cpu.halt, h]

private theorem writeOperand_flags (state : Cpu) (size : Size)
    (next : Val) (dst : Operand) (value : Val) :
    (state.writeOperand size next dst value).flags = state.flags := by
  cases dst with
  | reg dst high => rfl
  | mem ea => rfl
  | imm value => exact halt_flags state _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
/-- The scalar forms used by measurement preserve the direction flag. -/
theorem step_preserves_df {state : Cpu} {form : Form} {length : Nat}
    (live : state.stopped = false) (locking : form.operation.lockIllegal = false) :
    (X86.step ⟨form.operation, length⟩ state).flags.df = state.flags.df := by
  cases form <;> dsimp only [Form.operation] at locking ⊢
  all_goals simp only [X86.step, live, locking, Bool.false_eq_true, if_false]
  all_goals repeat' first
    | rfl
    | simp only [Cpu.setRip, Cpu.setRipChecked, Cpu.setReg_flags, Cpu.setFlags_flags, Cpu.push,
        Cpu.popValue, bitScanStep, Cpu.undefBit, Cpu.writeMem_flags, halt_flags, writeOperand_flags]
    | split

end Rlp.X86_64
