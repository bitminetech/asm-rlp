import RlpProofs.ARM64.MeasurePath
import RlpProofs.ARM64.Arithmetic

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def initializeCursor : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x6 .x2 8 false, .logicalShift .W64 .ORR .x7 .xzr .x4 .LSL 0]

set_option maxRecDepth 16384 in
private theorem cursor_checked : CheckedFragment 0x268 initializeCursor := by
  unfold initializeCursor
  repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog state; cases state; exact ⟨rfl, rfl, rfl⟩)
    | decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
/-- The accepted capacity path initializes its length table and record
cursor in two protected register-only retirements. -/
theorem measure_initialize_trace {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x268) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base) :
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
      after.pc = base + 0x270 ∧ after.mem = state.mem ∧ after.status = .Running ∧
      after.sp = state.sp ∧ nonvolatile after = nonvolatile state ∧ after.vregs = state.vregs ∧
      after.regs = ((state.writeReg64 .x6 (state.readReg64 .x2 + 8)).writeReg64 .x7
        (state.readReg64 .x4)).regs ∧
      trace = [measureEvent (base + 0x268) state.sp, measureEvent (base + 0x26c) state.sp] := by
  let after := executeFragment (program base) state initializeCursor
  have admits : ∀ inst ∈ initializeCursor, instructionClass inst = true ∧
      (∀ s, dataAccesses inst s = []) ∧ ∀ s, returnsTo inst s ret = false := by
    intro inst member
    simp only [initializeCursor, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨trace, path, len, _, shape⟩ :=
    cursor_checked.trace (ret := ret) (by rw [imageBytes_eq]; decide : 0x268 + 4 * initializeCursor.length ≤ imageBytes)
      admits pc loaded running code
  obtain ⟨_, memory, active, next⟩ := cursor_checked.executes pc loaded running
  refine ⟨after, trace, path, len, next, memory, active, rfl, ?_, rfl, ?_, ?_⟩
  · simp (config := {decide := true}) [after, executeFragment, initializeCursor,
      Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x6, Arm64.Reg.x7]
  · simp (config := {decide := true}) [after, executeFragment, initializeCursor,
      Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result,
      Arm64.Reg.x4, Arm64.Reg.x6, Arm64.Reg.x7]
    rfl
  · rw [shape]
    let one := (program base).evalInst (.addSubImm .W64 .ADD .x6 .x2 8 false) state
    have nextPC : one.pc = base + 0x26c := by
      rw [show one.pc = state.pc + 4 by cases state; rfl, pc, BitVec.add_assoc]
      rfl
    change [measureEvent state.pc state.sp, measureEvent one.pc state.sp] = _
    rw [pc, nextPC]

end Rlp.ARM64
