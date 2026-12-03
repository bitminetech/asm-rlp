import RlpProofs.ARM64.EncodeFrameSave
import RlpProofs.ARM64.EncodeMeasureLink

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def installEncodeFrame : Arm64.Instr := .addSubImm .W64 .ADD .x29 .sp 0 false

set_option maxRecDepth 16384 in
/-- MOV X29, SP installs the actual allocated frame address. -/
theorem encode_install_fp {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x394#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    let after := (s.writeReg64 .x29 s.sp).advancePC
    ∃ trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 1 ∧
      after.pc = base + 0x398#64 ∧ trace = [measureEvent (base + 0x394#64) s.sp] := by
  let after := (s.writeReg64 .x29 s.sp).advancePC
  have decoded : imageInstruction 0x394 = some installEncodeFrame := by decide +kernel
  have actual := step_loaded (by decide) decoded pc loaded running
  have move : Arm64.Step (program base) s after := by
    simpa [installEncodeFrame, after, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result] using actual
  have one := ProtectedRetirement.of_step (by decide) decoded pc loaded running (by exact running)
    move rfl (fetch_protected code (by decide) pc)
    (by simp [ProtectedAccesses, dataAccesses, installEncodeFrame])
  refine ⟨_, .next one rfl (.empty _), rfl, by simp [after, pc, BitVec.add_assoc], ?_⟩
  change [measureEvent s.pc s.sp] = _
  rw [pc]

def encodeEstablishedFrame (allocated : Arm64.State) : Arm64.State :=
  let fp := (allocated.writeReg64 .x29 allocated.sp).advancePC
  let args := (fp.setMem (EncodeFrameSave.args.memory fp)).advancePC
  (args.setMem (EncodeFrameSave.scratchOutput.memory args)).advancePC

def encodeLinkedState (base : Addr) (established : Arm64.State) : Arm64.State :=
  let saved := executeFragment (program base) established encodeSaveArguments
  (saved.writeReg64 .x30 (base + 0x3b4#64)).setPC (base + 0x240#64)

private theorem frame_save_writable (save : EncodeFrameSave) (s : Arm64.State) (a : Addr) (n : Nat) :
    (save.memory s).canWrite a n = s.mem.canWrite a n := by
  change ((s.mem.writeSized .X64 _ _).writeSized .X64 _ _).canWrite a n = _
  simp only [canWrite_writeSized]

set_option maxRecDepth 16384 in
/-- The three prologue instructions after allocation establish X29, save
the argument registers, and leave the actual cursor at the argument moves. -/
theorem encode_save_frame {P : Addr → Prop} {base ret : Addr} {allocated : Arm64.State}
    (pc : allocated.pc = base + 0x394#64) (mapped : (program base).CodeLoaded allocated.mem)
    (live : allocated.status = .Running) (code : CodeProtected P base)
    (aligned : allocated.spAligned = true)
    (writes : ∀ offset ∈ [16#64, 24#64, 32#64, 40#64],
      allocated.mem.canWrite (allocated.sp + offset) 8 = true)
    (owns : ∀ lane, lane < 48 → P (allocated.sp + BitVec.ofNat 64 lane)) :
    let final := encodeEstablishedFrame allocated
    ∃ trace, ProtectedPrefix P base ret allocated trace final ∧ trace.length = 3 ∧
      (program base).CodeLoaded final.mem ∧ final.status = .Running ∧
      final.pc = base + 0x3a0#64 ∧ final.sp = allocated.sp := by
  let fp := (allocated.writeReg64 .x29 allocated.sp).advancePC
  obtain ⟨first, install, installCount, toSave, _⟩ :=
    encode_install_fp (ret := ret) pc mapped live code
  have atArgs : fp.pc = base + 0x398#64 := toSave
  have access (offset : Nat) (width : offset + 16 ≤ 48) (lane : Nat) (fits : lane < 16) :
      P (allocated.sp + BitVec.ofNat 64 offset + BitVec.ofNat 64 lane) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact owns (offset + lane) (by omega)
  have fp16 : fp.mem.canWrite (fp.sp + 16#64) 8 = true := writes _ (by simp)
  have fp24 : fp.mem.canWrite (fp.sp + 16#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 16#64 + 8#64 = 24#64 from rfl]
    exact writes _ (by simp)
  obtain ⟨argPath, argMap⟩ := EncodeFrameSave.args.retire (ret := ret) atArgs
    (by exact mapped) (by exact live) code (by exact aligned) fp16 fp24 (access 16 (by decide))
  let args := (fp.setMem (EncodeFrameSave.args.memory fp)).advancePC
  have atExtra : args.pc = base + 0x39c#64 := by simp [args, Arm64.State.setMem, atArgs, BitVec.add_assoc]
  have args32 : args.mem.canWrite (args.sp + 32#64) 8 = true := by
    change (EncodeFrameSave.args.memory fp).canWrite (allocated.sp + 32#64) 8 = true
    rw [frame_save_writable]
    exact writes _ (by simp)
  have args40 : args.mem.canWrite (args.sp + 32#64 + 8#64) 8 = true := by
    change (EncodeFrameSave.args.memory fp).canWrite (allocated.sp + 32#64 + 8#64) 8 = true
    rw [frame_save_writable, BitVec.add_assoc, show 32#64 + 8#64 = 40#64 from rfl]
    exact writes _ (by simp)
  obtain ⟨outPath, finalMap⟩ := EncodeFrameSave.scratchOutput.retire (ret := ret) atExtra
    argMap (by exact live) code (by exact aligned) args32 args40 (access 32 (by decide))
  refine ⟨_, (install.append argPath).append outPath, by simp [installCount], finalMap, live, ?_, rfl⟩
  change ((args.setMem (EncodeFrameSave.scratchOutput.memory args)).advancePC).pc = _
  simp [Arm64.State.setMem, atExtra, BitVec.add_assoc]

end Rlp.ARM64
