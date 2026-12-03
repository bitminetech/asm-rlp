import RlpProofs.ARM64.EncodeSizeBody
import Proofs.ARM64.ImportedFetchMemory

namespace Rlp.ARM64

open Crypto.ARM64.Imported

def saveFrame : Arm64.Instr := .stp .W64 .x29 .x30 (.PreIndex .sp (-32#64))

private def frameStack (s : Arm64.State) : Addr := s.sp + (-32#64)

def framePushMemory (s : Arm64.State) : Arm64.Memory :=
  (s.mem.writeSized .X64 (frameStack s) (s.readReg64 .x29)).writeSized .X64
    (frameStack s + 8#64) (s.readReg64 .x30)

private def pushedState (s : Arm64.State) (stack : Addr) (memory : Arm64.Memory) : Arm64.State :=
  ((s.setMem memory).writeReg64 .sp stack).advancePC

def framePushed (s : Arm64.State) : Arm64.State :=
  pushedState s (frameStack s) (framePushMemory s)

private theorem framePushEval {base : Addr} {s : Arm64.State}
    (stackAligned : s.spAligned = true)
    (frame0 : s.mem.canWrite (frameStack s) 8 = true)
    (frame8 : s.mem.canWrite (frameStack s + 8#64) 8 = true) :
    (program base).evalInst saveFrame s = framePushed s := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault")
     else if !(s.mem.canWrite (frameStack s) 8 && s.mem.canWrite (frameStack s + 8#64) 8)
       then s.setStatus (.Exception "permission fault")
       else framePushed s) = framePushed s
  rw [stackAligned, frame0, frame8]
  rfl

private theorem saveFrameDecoded : imageInstruction 0x350 = some saveFrame := by decide +kernel

private theorem framePushAccess {P : Addr → Prop} {s : Arm64.State}
    (frame : ∀ lane, lane < 16 → P (s.sp + (-32#64) + BitVec.ofNat 64 lane)) :
    ProtectedAccesses P saveFrame s := by
  intro access member lane fits
  simp [saveFrame, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Arm64.State.readReg64] at member
  rcases member with rfl | rfl
  · exact frame lane (by have h : lane < 8 := fits; omega)
  · have h : lane < 8 := fits
    have covered := frame (8 + lane) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at covered
    exact covered

private theorem retiredEval {prog : Arm64.Program} {s t : Arm64.State} {inst : Arm64.Instr}
    (running : s.status = .Running) (live : t.status = .Running)
    (fetched : prog.fetchMem s.mem s.pc = some inst)
    (evaluated : prog.evalInst inst s = t) : retire prog s = some (inst, t) := by
  simp only [retire, running, if_pos, fetched, Bind.bind, Option.bind, evaluated, live]

private theorem pushedState_running {s : Arm64.State} (stack : Addr) (memory : Arm64.Memory)
    (running : s.status = Arm64.ExecStatus.Running) :
    (pushedState s stack memory).status = Arm64.ExecStatus.Running := running

theorem framePushed_running {s : Arm64.State} (running : s.status = Arm64.ExecStatus.Running) :
    (framePushed s).status = Arm64.ExecStatus.Running :=
  pushedState_running (frameStack s) (framePushMemory s) running

private theorem pushedState_pc (s : Arm64.State) (stack : Addr) (memory : Arm64.Memory) :
    (pushedState s stack memory).pc = s.pc + 4#64 := rfl

private theorem pushedState_sp (s : Arm64.State) (stack : Addr) (memory : Arm64.Memory) :
    (pushedState s stack memory).sp = stack := rfl

private theorem pushedState_mem (s : Arm64.State) (stack : Addr) (memory : Arm64.Memory) :
    (pushedState s stack memory).mem = memory := rfl

theorem framePushed_pc (s : Arm64.State) : (framePushed s).pc = s.pc + 4#64 :=
  pushedState_pc s (frameStack s) (framePushMemory s)

theorem framePushed_sp (s : Arm64.State) : (framePushed s).sp = s.sp + (-32#64) :=
  pushedState_sp s (frameStack s) (framePushMemory s)

theorem framePushed_mem (s : Arm64.State) : (framePushed s).mem = framePushMemory s :=
  pushedState_mem s (frameStack s) (framePushMemory s)

private theorem pushedState_gpr (s : Arm64.State) (stack : Addr) (memory : Arm64.Memory)
    (i : BitVec 5) : (pushedState s stack memory).readReg64 (.gpr i) = s.readReg64 (.gpr i) := rfl

theorem framePushed_gpr (s : Arm64.State) (i : BitVec 5) :
    (framePushed s).readReg64 (.gpr i) = s.readReg64 (.gpr i) :=
  pushedState_gpr s (frameStack s) (framePushMemory s) i

private theorem pushedState_vregs (s : Arm64.State) (stack : Addr) (memory : Arm64.Memory) :
    (pushedState s stack memory).vregs = s.vregs := rfl

theorem framePushed_vregs (s : Arm64.State) : (framePushed s).vregs = s.vregs :=
  pushedState_vregs s (frameStack s) (framePushMemory s)

theorem framePushMemory_words (s : Arm64.State) :
    framePushMemory s = (s.mem.write64 (s.sp + (-32#64)) (s.readReg64 .x29)).write64
      (s.sp + (-32#64) + 8#64) (s.readReg64 .x30) := rfl

theorem framePushMemory_writable (s : Arm64.State) (addr : Addr) (n : Nat) :
    (framePushMemory s).canWrite addr n = s.mem.canWrite addr n := by
  simp only [framePushMemory, canWrite_writeSized]

/-- The first wrapper instruction allocates the stack frame and saves the
caller frame pointer and return link at their architectural stack addresses. -/
theorem encode_size_frame_push {P : Addr → Prop} {base : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 0x350) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (stackAligned : s.spAligned = true)
    (frame0 : s.mem.canWrite (s.sp + (-32#64)) 8 = true)
    (frame8 : s.mem.canWrite (s.sp + (-32#64) + 8#64) 8 = true)
    (frame : ∀ lane, lane < 16 → P (s.sp + (-32#64) + BitVec.ofNat 64 lane)) :
    ProtectedRetirement P base s saveFrame (framePushed s) := by
  have fetched : (program base).fetchMem s.mem s.pc = some saveFrame :=
    fetch_loaded (offset := 0x350) (by decide) saveFrameDecoded pc loaded
  exact ⟨retiredEval (prog := program base) (s := s) (t := framePushed s) (inst := saveFrame)
      running (framePushed_running running) fetched (framePushEval stackAligned frame0 frame8),
    rfl, fetch_protected (off := 0x350) code (by rw [imageBytes_eq]; decide) pc,
    framePushAccess (P := P) (s := s) frame, ⟨0x350, by decide, pc, saveFrameDecoded⟩⟩

theorem framePushMemory_loaded {base : Addr} {s : Arm64.State}
    (loaded : (program base).CodeLoaded s.mem)
    (frame0 : s.mem.canWrite (s.sp + (-32#64)) 8 = true)
    (frame8 : s.mem.canWrite (s.sp + (-32#64) + 8#64) 8 = true) :
    (program base).CodeLoaded (framePushMemory s) := by
  let stack := frameStack s
  have kept := codeLoaded_writeSized (prog := program base) loaded .X64 stack
    (s.readReg64 .x29) frame0
  exact codeLoaded_writeSized (prog := program base) kept .X64 (stack + 8#64) (s.readReg64 .x30) (by
    simpa only [canWrite_writeSized] using frame8)

end Rlp.ARM64
