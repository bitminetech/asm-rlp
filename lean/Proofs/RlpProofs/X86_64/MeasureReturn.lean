import RlpProofs.X86_64.Measure

namespace Rlp.X86_64

open X86

inductive MeasureExit where
  | success | insufficientScratch | overflow
  deriving DecidableEq

def MeasureExit.offset : MeasureExit → Nat
  | .success => 0x34e
  | .insufficientScratch => 0x351
  | .overflow => 0x357

def MeasureExit.width : MeasureExit → Nat
  | .success => 2
  | _ => 5

def MeasureExit.value : MeasureExit → Val
  | .success => 0
  | .insufficientScratch => 1
  | .overflow => 7

private def MeasureExit.form : MeasureExit → Form
  | .success => .binary .xor .d (.reg .rax) (.reg .rax)
  | .insufficientScratch => .move .d (.reg .rax) (.imm 1)
  | .overflow => .move .d (.reg .rax) (.imm 7)

set_option maxRecDepth 10000 in
private theorem MeasureExit.decoded (exit : MeasureExit) :
    imageDecode exit.offset = some (exit.form, exit.width) ∧
      imageDecode (exit.offset + exit.width) = some (.ret, 1) := by
  cases exit <;> decide +kernel

private def MeasureExit.setStatus (exit : MeasureExit) (state : Cpu) : Cpu :=
  let next := { state with
    regs := state.regs.set .rax exit.value
    rip := state.rip + BitVec.ofNat 64 exit.width }
  match exit with
  | .success =>
    { next with
      flags := Flags.logic .d 0 (state.oracle.bits state.oracle.cursor) state.flags
      oracle := { state.oracle with cursor := state.oracle.cursor + 1 } }
  | _ => next

set_option maxRecDepth 10000 in
private theorem MeasureExit.step_status (exit : MeasureExit) (s : Cpu) (live : s.ms = none) :
    X86.step ⟨exit.form.operation, exit.width⟩ s = exit.setStatus s := by
  cases exit
  · rw [show MeasureExit.success.form.operation = .bin .xor .d (.reg .rax) (.reg .rax) from rfl]
    rw [step_xor_reg_reg .d .rax .rax live]
    simp [MeasureExit.setStatus, MeasureExit.value, Value.trunc, Value.writeView]
  · rw [show MeasureExit.insufficientScratch.form.operation = .mov .d (.reg .rax) (.imm 1) from rfl]
    rw [step_mov_reg_imm .d .rax 1 live]
    simp [MeasureExit.setStatus, MeasureExit.value, Value.writeView] <;> rfl
  · rw [show MeasureExit.overflow.form.operation = .mov .d (.reg .rax) (.imm 7) from rfl]
    rw [step_mov_reg_imm .d .rax 7 live]
    simp [MeasureExit.setStatus, MeasureExit.value, Value.writeView] <;> rfl

set_option maxRecDepth 10000 in
/-- All three exits of the measure routine return the linked status through the
caller's saved return address using exactly two fetched instructions. -/
theorem MeasureExit.returns (exit : MeasureExit) {base : Val} {state : Cpu}
    {allowed : Access → Bool} (tick : Nat)
    (pc : state.rip = base + BitVec.ofNat 64 exit.offset)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (safe : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (fetchStatus : allowed ⟨.fetch, state.rip, exit.width⟩ = true)
    (fetchReturn : allowed ⟨.fetch, base + BitVec.ofNat 64 (exit.offset + exit.width), 1⟩ = true)
    (readLink : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true) :
    ∃ out events, runUntilReturn base allowed sequential 2 0 tick state = some (out, events) ∧
      events.length = 2 ∧ out.rip = state.mem.readSize .q (state.regs.get .rsp) ∧
      out.regs.get .rax = exit.value ∧ out.regs.get .rsp = state.regs.get .rsp + 8 ∧
      out.mem = state.mem ∧ out.ms = none := by
  let withStatus := exit.setStatus state
  have rsp : withStatus.regs.get .rsp = state.regs.get .rsp := by
    cases exit <;> simp [withStatus, MeasureExit.setStatus, Regs.get_set_ne]
  have mem : withStatus.mem = state.mem := by cases exit <;> rfl
  have running : withStatus.ms = none := by cases exit <;> exact live
  have nextPC : withStatus.rip = base + BitVec.ofNat 64 (exit.offset + exit.width) := by
    have advance : withStatus.rip = state.rip + BitVec.ofNat 64 exit.width := by cases exit <;> rfl
    rw [advance, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have grant : (observation exit.form exit.width state).accesses.all allowed = true := by
    cases exit <;>
      change (allowed ⟨.fetch, state.rip, _⟩ && true) = true <;>
      exact congrArg (fun x => x && true) fetchStatus
  have first := stepLoaded_of_image image pc exit.decoded.1 live grant
    (by rw [exit.step_status state live]; exact running)
  rw [exit.step_status state live] at first
  have retSafe : canonical (withStatus.readMem .q (withStatus.regs.get .rsp)) = true := by
    change canonical (withStatus.mem.readSize .q (withStatus.regs.get .rsp)) = true
    rwa [mem, rsp]
  let out : Cpu := { withStatus with
    regs := withStatus.regs.set .rsp (state.regs.get .rsp + 8)
    rip := state.mem.readSize .q (state.regs.get .rsp) }
  have sem : X86.step ⟨Form.ret.operation, 1⟩ withStatus = out := by
    change X86.step ⟨.ret, 1⟩ withStatus = out
    rw [step_ret_taken running retSafe]
    simp [out, Cpu.setReg, Cpu.readMem, Value.writeView, rsp, mem]
  have allowReturn : (observation .ret 1 withStatus).accesses.all allowed = true := by
    change (allowed ⟨.fetch, withStatus.rip, 1⟩ &&
      (allowed ⟨.read, withStatus.regs.get .rsp, 8⟩ && true)) = true
    rw [nextPC, rsp, fetchReturn, readLink]
    rfl
  have second := stepLoaded_of_image (mem ▸ image) nextPC exit.decoded.2 running allowReturn
    (by rw [sem]; exact running)
  rw [sem] at second
  have ordinary : exit.form ≠ .ret := by cases exit <;> decide
  have depth : exit.form.depthAfter 0 = 0 := by cases exit <;> rfl
  have tail : runUntilReturn base allowed sequential 1 (exit.form.depthAfter 0) (tick + 1) withStatus =
      some (out, [observation .ret 1 withStatus]) := by
    rw [depth]
    exact runUntilReturn_return second
  refine ⟨out, [observation exit.form exit.width state, observation .ret 1 withStatus],
    runUntilReturn_prepend first (.inl ordinary) tail, rfl, rfl, ?_, ?_, mem, running⟩
  · change (withStatus.regs.set .rsp (state.regs.get .rsp + 8)).get .rax = _
    rw [Regs.get_set_ne]
    · cases exit <;> simp [withStatus, MeasureExit.setStatus]
    · decide
  · change (withStatus.regs.set .rsp (state.regs.get .rsp + 8)).get .rsp = _
    rw [Regs.get_set_same]

end Rlp.X86_64
