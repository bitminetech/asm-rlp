import RlpProofs.ARM64.EncodeSizeBody
import RlpProofs.ARM64.EncodeSizeEvent
import Proofs.ARM64.ImportedFetchMemory

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def installFrame : Arm64.Instr := .addSubImm .W64 .ADD .x29 .sp 0 false
private def moveScratch : Arm64.Instr := .logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0
private def moveOutput : Arm64.Instr := .logicalShift .W64 .ORR .x20 .xzr .x3 .LSL 0
private def callMeasure : Arm64.Instr := .bl (-0x124#64)

set_option maxRecDepth 16384 in
/-- MOV X29, SP installs the actual allocated frame address. -/
theorem encode_size_install_fp {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x354#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    let after := (s.writeReg64 .x29 s.sp).advancePC
    ∃ trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 1 ∧
      after.pc = base + 0x358#64 ∧ trace = [measureEvent (base + 0x354#64) s.sp] := by
  let after := (s.writeReg64 .x29 s.sp).advancePC
  have decoded : imageInstruction 0x354 = some installFrame := by decide +kernel
  have actual := step_loaded (by decide) decoded pc loaded running
  have move : Arm64.Step (program base) s after := by
    simpa [installFrame, after, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result] using actual
  have one := ProtectedRetirement.of_step (by decide) decoded pc loaded running (by exact running)
    move rfl (fetch_protected code (by decide) pc)
    (by simp [ProtectedAccesses, dataAccesses, installFrame])
  refine ⟨_, .next one rfl (.empty _), rfl, by simp [after, pc, BitVec.add_assoc], ?_⟩
  change [measureEvent s.pc s.sp] = _
  rw [pc]

set_option maxRecDepth 16384 in
/-- Save the wrapper's two argument addresses in its callee-saved registers,
then execute the real BL with the address of the immediate continuation. -/
theorem encode_size_branch_to_measure {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x35c#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    let a := (s.writeReg64 .x19 (s.readReg64 .x2)).advancePC
    let b := (a.writeReg64 .x20 (s.readReg64 .x3)).advancePC
    let after := (b.writeReg64 .x30 (base + 0x368#64)).setPC (base + 0x240#64)
    ∃ trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 3 ∧
      trace = [measureEvent (base + 0x35c#64) s.sp, measureEvent (base + 0x360#64) s.sp,
        measureEvent (base + 0x364#64) s.sp] := by
  let a := (s.writeReg64 .x19 (s.readReg64 .x2)).advancePC
  let b := (a.writeReg64 .x20 (s.readReg64 .x3)).advancePC
  let after := (b.writeReg64 .x30 (base + 0x368#64)).setPC (base + 0x240#64)
  have first : imageInstruction 0x35c = some moveScratch := by decide +kernel
  have second : imageInstruction 0x360 = some moveOutput := by decide +kernel
  have third : imageInstruction 0x364 = some callMeasure := by decide +kernel
  have step1 : Arm64.Step (program base) s a := by
    have actual := step_loaded (by decide) first pc loaded running
    simpa [moveScratch, a, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg] using actual
  have pc1 : a.pc = base + 0x360#64 := by simp [a, pc, BitVec.add_assoc]
  have step2 : Arm64.Step (program base) a b := by
    have actual := step_loaded (state := a) (by decide) second pc1 (by exact loaded) (by exact running)
    simpa (config := {decide := true}) [moveOutput, a, b, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.Reg.x19, Arm64.Reg.x3] using actual
  have pc2 : b.pc = base + 0x364#64 := by simp [b, pc1, BitVec.add_assoc]
  have step3 : Arm64.Step (program base) b after := by
    have actual := step_loaded (state := b) (by decide) third pc2 (by exact loaded) (by exact running)
    have target : b.pc + (-0x124#64) = base + 0x240#64 := by
      rw [pc2, BitVec.add_assoc]
      rfl
    have nested : b.pc + 4#64 = base + 0x368#64 := by
      rw [pc2, BitVec.add_assoc]
      rfl
    change Arm64.Step (program base) b
      ((b.writeReg64 .x30 (b.pc + 4#64)).setPC (b.pc + (-0x124#64))) at actual
    rw [nested, target] at actual
    exact actual
  have c1 := ProtectedRetirement.of_step (by decide) first pc loaded running (by exact running)
    step1 rfl (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses, dataAccesses, moveScratch])
  have c2 := ProtectedRetirement.of_step (by decide) second pc1 (by exact loaded) (by exact running) (by exact running)
    step2 rfl (fetch_protected code (by decide) pc1) (by simp [ProtectedAccesses, dataAccesses, moveOutput])
  have c3 := ProtectedRetirement.of_step (by decide) third pc2 (by exact loaded) (by exact running) (by exact running)
    step3 rfl (fetch_protected code (by decide) pc2) (by simp [ProtectedAccesses, dataAccesses, callMeasure])
  refine ⟨_, .next c1 rfl (.next c2 rfl (.next c3 rfl (.empty _))), rfl, ?_⟩
  change [measureEvent s.pc s.sp, measureEvent a.pc s.sp, measureEvent b.pc s.sp] = _
  rw [pc, pc1, pc2]

private def saveArgumentRegisters : Arm64.Instr := .stp .W64 .x19 .x20 (.Offset .sp 16#64)

def saveArgumentMemory (s : Arm64.State) : Arm64.Memory :=
  (s.mem.writeSized .X64 (s.sp + 16#64) (s.readReg64 .x19)).writeSized .X64
    (s.sp + 24#64) (s.readReg64 .x20)

set_option maxRecDepth 16384 in
/-- The second stack store saves X19 and X20 in the upper half of the wrapper's
allocated frame. It changes neither the already allocated frame nor the link. -/
theorem encode_size_save_arguments {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x358#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (aligned : s.spAligned = true)
    (w16 : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (w24 : s.mem.canWrite (s.sp + 24#64) 8 = true)
    (frame : ∀ lane, 16 ≤ lane → lane < 32 → P (s.sp + BitVec.ofNat 64 lane)) :
    let after := (s.setMem (saveArgumentMemory s)).advancePC
    ∃ trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 1 ∧
      after.pc = base + 0x35c#64 ∧ (program base).CodeLoaded after.mem ∧
      trace = [encodeSizeSavePair (base + 0x358#64) s.sp (s.sp + 16#64)] := by
  let after := (s.setMem (saveArgumentMemory s)).advancePC
  have decoded : imageInstruction 0x358 = some saveArgumentRegisters := by decide +kernel
  have physical : Arm64.Step (program base) s after := by
    have actual := step_loaded (by decide) decoded pc loaded running
    rw [show s.sp + 24#64 = (s.sp + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl] at w24
    change Arm64.Step (program base) s
      (if !s.spAligned then s.setStatus (.Exception "SP alignment fault")
       else if !(s.mem.canWrite (s.sp + 16#64) 8 && s.mem.canWrite ((s.sp + 16#64) + 8#64) 8)
         then s.setStatus (.Exception "permission fault")
         else ((s.setMem ((s.mem.writeSized .X64 (s.sp + 16#64) (s.readReg64 .x19)).writeSized .X64
           ((s.sp + 16#64) + 8#64) (s.readReg64 .x20))).advancePC)) at actual
    rw [aligned, w16, w24] at actual
    simpa only [after, saveArgumentMemory, BitVec.add_assoc] using actual
  have accesses : ProtectedAccesses P saveArgumentRegisters s := by
    intro access member lane fits
    simp [saveArgumentRegisters, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.State.readReg64, BitVec.add_assoc] at member
    rcases member with rfl | rfl
    · have width : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using frame (16 + lane) (by omega) (by omega)
    · have width : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using frame (24 + lane) (by omega) (by omega)
  have checked := ProtectedRetirement.of_step (by decide) decoded pc loaded running (by exact running)
    physical rfl (fetch_protected code (by decide) pc) accesses
  have kept := codeLoaded_writeSized loaded .X64 (s.sp + 16#64) (s.readReg64 .x19) w16
  have afterLoaded : (program base).CodeLoaded (saveArgumentMemory s) := by
    exact codeLoaded_writeSized kept .X64 (s.sp + 24#64) (s.readReg64 .x20) (by
      simpa only [canWrite_writeSized] using w24)
  refine ⟨_, .next checked rfl (.empty _), rfl, by simp [after, Arm64.State.setMem, pc, BitVec.add_assoc],
    afterLoaded, ?_⟩
  simp [encodeSizeSavePair, observation, saveArgumentRegisters, dataAccesses,
    Arm64.evalAddrMode, Arm64.MemWidth.bytes, BitVec.add_assoc, measureEvent, timingInputs, pc]
  exact ⟨rfl, rfl⟩

end Rlp.ARM64
