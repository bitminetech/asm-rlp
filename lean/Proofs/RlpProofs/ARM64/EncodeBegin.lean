import RlpProofs.ARM64.EncodeFrameSave
import RlpProofs.ARM64.EncodeMeasureLink

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def installEncodeFrame : Arm64.Instr := .addSubImm .W64 .ADD .x29 .sp 0 false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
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
  simp only [EncodeFrameSave.memory, writePair, canWrite_write64]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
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
      final.pc = base + 0x3a0#64 ∧ final.sp = allocated.sp ∧
      trace = [measureEvent (base+0x394#64) allocated.sp,
        encodeSizeSavePair (base+0x398#64) allocated.sp (allocated.sp+16#64),
        encodeSizeSavePair (base+0x39c#64) allocated.sp (allocated.sp+32#64)] := by
  let fp := (allocated.writeReg64 .x29 allocated.sp).advancePC
  obtain ⟨first, install, installCount, toSave, installEvents⟩ :=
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
  refine ⟨_, (install.append argPath).append outPath, by simp [installCount], finalMap, live, ?_, rfl, ?_⟩
  · change ((args.setMem (EncodeFrameSave.scratchOutput.memory args)).advancePC).pc = _
    simp [Arm64.State.setMem, atExtra, BitVec.add_assoc] 
  · rw [installEvents]
    have fpSP : fp.sp = allocated.sp := rfl
    have argsSP : args.sp = allocated.sp := rfl
    rw [EncodeFrameSave.event, EncodeFrameSave.event, atArgs, atExtra, fpSP, argsSP]
    rfl

def encodeEntryState (base : Addr) (s : Arm64.State) : Arm64.State :=
  encodeLinkedState base (encodeEstablishedFrame (encodeFramePushed s))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
/-- All nine native entry retirements establish the stack frame and the
actual linked measurement continuation. -/
theorem encode_entry_prefix {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x390#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (aligned : s.spAligned = true) (frameAligned : (encodeFramePushed s).spAligned = true)
    (writes : ∀ offset ∈ [0#64, 8#64, 16#64, 24#64, 32#64, 40#64],
      s.mem.canWrite (encodeStack s + offset) 8 = true)
    (owns : ∀ lane, lane < 48 → P (encodeStack s + BitVec.ofNat 64 lane)) :
    let final := encodeEntryState base s
    ∃ trace, ProtectedPrefix P base ret s trace final ∧ trace.length = 9 ∧
      (program base).CodeLoaded final.mem ∧ final.status = .Running ∧
      final.pc = base + 0x240#64 ∧ final.readReg64 .x30 = base + 0x3b4#64 ∧
      trace = encodeEntryEvents base s.sp (encodeStack s) := by
  let allocated := encodeFramePushed s
  have w0 : s.mem.canWrite (encodeStack s) 8 = true := by simpa using writes 0#64 (by simp)
  obtain ⟨push, keep⟩ := encode_push_frame (ret := ret) pc mapped live code aligned w0
    (writes 8#64 (by simp)) (fun i h => owns i (by omega))
  have facts := encodeFramePushed_facts s
  have atSetup : allocated.pc = base + 0x394#64 := by
    rw [facts.2.1, pc, BitVec.add_assoc]
    rfl
  have setupWrite (offset : Addr) (used : offset ∈ [16#64, 24#64, 32#64, 40#64]) :
      allocated.mem.canWrite (allocated.sp + offset) 8 = true := by
    change (encodeFramePushed s).mem.canWrite ((encodeFramePushed s).sp + offset) 8 = true
    rw [encodeFramePushed_writable, facts.1]
    exact writes offset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ used))
  have setupOwn (lane : Nat) (fits : lane < 48) : P (allocated.sp + BitVec.ofNat 64 lane) := by
    rw [facts.1]
    exact owns lane fits
  obtain ⟨frameTrace, setup, size, kept, active, readyPC, frameSP, frameEvents⟩ :=
    encode_save_frame (ret := ret) atSetup keep (facts.2.2.2.trans live) code frameAligned setupWrite setupOwn
  obtain ⟨callTrace, call, count, destination, link, alive, memory, callEvents⟩ :=
    encode_measure_link (ret := ret) readyPC kept active code
  have finalMap : (program base).CodeLoaded (encodeEntryState base s).mem := by
    have afterMemory : (encodeEntryState base s).mem = (encodeEstablishedFrame allocated).mem := memory
    rw [afterMemory]
    exact kept
  refine ⟨_, (push.append setup).append call, by simp [size, count], finalMap, alive, destination, link, ?_⟩
  have actualStack : allocated.sp = encodeStack s := facts.1
  simp only [frameEvents, callEvents, frameSP, actualStack, encodeEntryEvents, List.singleton_append,
    List.cons_append, List.nil_append]

end Rlp.ARM64
