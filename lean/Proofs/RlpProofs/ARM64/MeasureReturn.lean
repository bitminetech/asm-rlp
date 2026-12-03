import RlpProofs.ARM64.Fragment
import Proofs.ARM64.ImportedRound

namespace Rlp.ARM64

open Crypto.ARM64.Imported

inductive MeasureExit where
  | success | insufficientScratch | overflow
  deriving DecidableEq

def MeasureExit.offset : MeasureExit → Nat
  | .success => 0x330
  | .insufficientScratch => 0x338
  | .overflow => 0x340

def MeasureExit.statusCode : MeasureExit → BitVec 16
  | .success => 0
  | .insufficientScratch => 1
  | .overflow => 7

private def MeasureExit.move (exit : MeasureExit) : Arm64.Instr :=
  .moveWide .W64 .MOVZ .x0 exit.statusCode 0

set_option maxRecDepth 16384 in
private theorem MeasureExit.decoded (exit : MeasureExit) :
    imageInstruction exit.offset = some exit.move ∧
      imageInstruction (exit.offset + 4) = some (.ret .x30) := by
  cases exit <;> decide +kernel

def measureExitState (exit : MeasureExit) (s : Arm64.State) : Arm64.State :=
  ((s.writeReg64 .x0 (exit.statusCode.zeroExtend 64)).advancePC).setPC (s.readReg64 .x30)

set_option maxRecDepth 16384 in
/-- All three measure exits write the recorded status to X0 and return through
X30 without touching memory or the stack. -/
theorem MeasureExit.returns (exit : MeasureExit) {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + BitVec.ofNat 64 exit.offset) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) :
    ∃ final, Arm64.Steps (program base) state final ∧ final.status = .Running ∧
      final.pc = state.readReg64 .x30 ∧ final.readReg64 .x0 = exit.statusCode.zeroExtend 64 ∧
      final.mem = state.mem ∧ final.sp = state.sp ∧ nonvolatile final = nonvolatile state ∧
      final = measureExitState exit state := by
  let withStatus := (state.writeReg64 .x0 (exit.statusCode.zeroExtend 64)).advancePC
  let final := withStatus.setPC (state.readReg64 .x30)
  have one : Arm64.Step (program base) state withStatus := by
    have actual := step_loaded (base := base) (state := state) (offset := exit.offset)
      (by cases exit <;> decide) exit.decoded.1 pc loaded running
    simpa (config := {decide := true}) [withStatus, MeasureExit.move, Arm64.Program.evalInst,
      Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg] using actual
  have next : withStatus.pc = base + BitVec.ofNat 64 (exit.offset + 4) := by
    simp [withStatus, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have two : Arm64.Step (program base) withStatus final := by
    have actual := step_loaded (base := base) (state := withStatus) (offset := exit.offset + 4)
      (by cases exit <;> decide) exit.decoded.2 next (by exact loaded) (by exact running)
    simpa (config := {decide := true}) [withStatus, final, Arm64.Program.evalInst,
      Arm64.execInstWithSvc] using actual
  refine ⟨final, .step one (.step two (.refl _)), running, rfl, ?_, rfl, rfl, ?_, rfl⟩
  · have result : final.readReg64 .x0 = withStatus.readReg64 .x0 := by cases state; rfl
    rw [result]
    simp (config := {decide := true}) [withStatus, Arm64.Reg.x0]
  · have unchanged : nonvolatile final = nonvolatile withStatus := by cases state; rfl
    rw [unchanged]
    simp (config := {decide := true}) [withStatus, Arm64.Reg.x0]

end Rlp.ARM64
