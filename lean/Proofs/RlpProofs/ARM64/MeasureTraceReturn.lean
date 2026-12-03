import RlpProofs.ARM64.MeasurePath
import RlpProofs.ARM64.MeasureReturn

namespace Rlp.ARM64

open Rlp.Baseline (Event)
open Crypto.ARM64.Imported

private def measureStatusMove (exit : MeasureExit) : Arm64.Instr :=
  .moveWide .W64 .MOVZ .x0 exit.statusCode 0

set_option maxRecDepth 16384 in
private theorem measureReturnSites (exit : MeasureExit) :
    imageInstruction exit.offset = some (measureStatusMove exit) ∧
      imageInstruction (exit.offset + 4) = some (.ret .x30) ∧ exit.offset + 8 ≤ imageBytes := by
  cases exit <;> decide +kernel

def measureReturnEvents (base sp : Addr) (exit : MeasureExit) : List Event :=
  [measureEvent (base + BitVec.ofNat 64 exit.offset) sp,
    measureEvent (base + BitVec.ofNat 64 (exit.offset + 4)) sp]

structure MeasureReturnTrace (P : Addr → Prop) (base : Addr) (exit : MeasureExit)
    (s out : Arm64.State) (trace : List Event) : Prop where
  path : ProtectedPath P base (s.readReg64 .x30) s trace out
  steps : trace.length = 2
  code : out.readReg64 .x0 = exit.statusCode.zeroExtend 64
  pc : out.pc = s.readReg64 .x30
  running : out.status = .Running
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  saved : nonvolatile out = nonvolatile s
  vectors : out.vregs = s.vregs
  reads : ∀ event ∈ trace, event.reads = []
  writes : ∀ event ∈ trace, event.writes = []
  observations : trace = measureReturnEvents base s.sp exit
  endpoint : out = measureExitState exit s

set_option maxRecDepth 16384 in
/-- Success, short scratch and overflow all use a two-retirement leaf return
with no data-memory traffic. -/
theorem measure_return_trace (exit : MeasureExit) {P : Addr → Prop}
    {base : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 exit.offset) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    ∃ out trace, MeasureReturnTrace P base exit s out trace := by
  let value := exit.statusCode.zeroExtend 64
  let one := (s.writeReg64 .x0 value).advancePC
  let out := one.setPC (s.readReg64 .x30)
  have first := step_loaded (state := s) (base := base) (offset := exit.offset)
    (by cases exit <;> decide) (measureReturnSites exit).1 pc mapped running
  have mov : Arm64.Step (program base) s one := by
    simpa (config := {decide := true}) [one, value, measureStatusMove, Arm64.Program.evalInst,
      Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg] using first
  have next : one.pc = base + BitVec.ofNat 64 (exit.offset+4) := by
    simp [one, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have linkage : one.readReg64 .x30 = s.readReg64 .x30 := by
    simp (config := {decide := true}) [one, Arm64.Reg.x0, Arm64.Reg.x30]
  have last := step_loaded (state := one) (base := base) (offset := exit.offset+4)
    (by cases exit <;> decide) (measureReturnSites exit).2.1 next (by exact mapped) (by exact running)
  have ret : Arm64.Step (program base) one out := by
    simpa [out, Arm64.Program.evalInst, Arm64.execInstWithSvc, linkage] using last
  have limit := (measureReturnSites exit).2.2
  have checkedMov := ProtectedRetirement.of_step (by cases exit <;> decide : exit.offset < 2^64)
    (measureReturnSites exit).1 pc mapped running (by exact running) mov (by rfl)
    (fetch_protected code (by omega) pc) (by simp [ProtectedAccesses, measureStatusMove, dataAccesses])
  have checkedRet := ProtectedRetirement.of_step (by cases exit <;> decide : exit.offset+4 < 2^64)
    (measureReturnSites exit).2.1 next (by exact mapped) (by exact running) (by exact running) ret (by rfl)
    (fetch_protected code (by omega) next) (by simp [ProtectedAccesses,dataAccesses])
  have path := ProtectedPath.more checkedMov (by rfl)
    (ProtectedPath.finish (ret := s.readReg64 .x30) checkedRet (by simp [returnsTo,out]))
  refine ⟨out, _, ⟨path, rfl, ?_, rfl, running, rfl, rfl, ?_, rfl, ?_, ?_, ?_, rfl⟩⟩
  · change one.readReg64 .x0 = _
    simp (config := {decide := true}) [one, value, Arm64.Reg.x0]
  · change nonvolatile one = nonvolatile s
    simp (config := {decide := true}) [one, Arm64.Reg.x0]
  · intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl

  · change [measureEvent s.pc s.sp, measureEvent one.pc s.sp] = _
    rw [pc, next]
    rfl

end Rlp.ARM64
