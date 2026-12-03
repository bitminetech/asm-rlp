import RlpProofs.ARM64.EncodeFrameEvents
import RlpProofs.ARM64.EncodeGuard

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def restoreScratchOut : Arm64.Instr := .ldp .W64 false .x21 .x22 (.Offset .sp 32)
private def restoreArguments : Arm64.Instr := .ldp .W64 false .x19 .x20 (.Offset .sp 16)
private def restoreFrame : Arm64.Instr := .ldp .W64 false .x29 .x30 (.PostIndex .sp 48)

set_option maxRecDepth 16384 in
/-- The actual paired loads and return restore the encoder's six saved words. -/
theorem encode_epilogue {P : Addr → Prop} {base : Addr} {s : Arm64.State}
    (parent19 parent20 parent21 parent22 parent29 link : Addr)
    (pc : s.pc = base + 0x518#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (aligned : s.spAligned = true)
    (readable : ∀ offset ∈ [0#64, 8#64, 16#64, 24#64, 32#64, 40#64], s.mem.canRead (s.sp + offset) 8 = true)
    (frame : ∀ lane, lane < 48 → P (s.sp + BitVec.ofNat 64 lane))
    (saved19 : s.mem.read64 (s.sp + 16#64) = parent19)
    (saved20 : s.mem.read64 (s.sp + 24#64) = parent20)
    (saved21 : s.mem.read64 (s.sp + 32#64) = parent21)
    (saved22 : s.mem.read64 (s.sp + 40#64) = parent22)
    (saved29 : s.mem.read64 s.sp = parent29)
    (saved30 : s.mem.read64 (s.sp + 8#64) = link) :
    ∃ final trace, ProtectedPath P base link s trace final ∧ trace.length = 4 ∧
      final.pc = link ∧ final.status = .Running ∧
      final.sp = s.sp + 48#64 ∧ final.mem = s.mem ∧ final.vregs = s.vregs ∧
      final.readReg64 .x0 = s.readReg64 .x0 ∧
      final.readReg64 .x19 = parent19 ∧ final.readReg64 .x20 = parent20 ∧
      final.readReg64 .x21 = parent21 ∧ final.readReg64 .x22 = parent22 ∧
      final.readReg64 .x29 = parent29 ∧ final.readReg64 .x30 = link ∧
      (∀ i : BitVec 5, i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 → i ≠ 22#5 → i ≠ 29#5 → i ≠ 30#5 →
        final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ trace = encodeExitEvents base s.sp := by
  let zero := ((s.writeReg64 .x21 parent21).writeReg64 .x22 parent22).advancePC
  let one := ((zero.writeReg64 .x19 parent19).writeReg64 .x20 parent20).advancePC
  let restoredSP := one.writeReg64 .sp (s.sp + 48#64)
  let restoredFP := restoredSP.writeReg64 .x29 parent29
  let two := (restoredFP.writeReg64 .x30 link).advancePC
  let final := two.setPC link
  have pre : imageInstruction 0x518 = some restoreScratchOut := by decide +kernel
  have r32 := readable 32#64 (by simp)
  have r40 := readable 40#64 (by simp)
  have step0 : Arm64.Step (program base) s zero := by
    have actual := step_loaded (by decide) pre pc loaded running
    simpa [restoreScratchOut, zero, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg,
      aligned, BitVec.add_assoc, r32, r40, saved21, saved22] using actual
  have pc0 : zero.pc = base + 0x51c#64 := by simp [zero, pc, BitVec.add_assoc]
  have first : imageInstruction 0x51c = some restoreArguments := by decide +kernel
  have second : imageInstruction 0x520 = some restoreFrame := by decide +kernel
  have third : imageInstruction 0x524 = some (.ret .x30) := by decide +kernel
  have r16 := readable 16#64 (by simp)
  have r24 := readable 24#64 (by simp)
  have step1 : Arm64.Step (program base) zero one := by
    have actual := step_loaded (state := zero) (by decide) first pc0 (by exact loaded) (by exact running)
    simpa [restoreArguments, one, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg,
      zero, aligned, BitVec.add_assoc, r16, r24, saved19, saved20] using actual
  have pc1 : one.pc = base + 0x520#64 := by simp [one, pc0, BitVec.add_assoc]
  have sp1 : one.readReg64 .sp = s.sp := rfl
  have aligned1 : one.spAligned = true := aligned
  have r0 : one.mem.canRead s.sp 8 = true := by simpa only [BitVec.add_zero] using readable 0#64 (by simp)
  have r8 : one.mem.canRead (s.sp + 8#64) 8 = true := readable 8#64 (by simp)
  have v29 : one.mem.read64 s.sp = parent29 := saved29
  have v30 : one.mem.read64 (s.sp + 8#64) = link := saved30
  have step2 : Arm64.Step (program base) one two := by
    have actual := step_loaded (state := one) (by decide) second pc1 (by exact loaded) (by exact running)
    simpa [restoreFrame, two, restoredFP, restoredSP, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg,
      aligned1, sp1, r0, r8, v29, v30] using actual
  have pc2 : two.pc = base + 0x524#64 := by simp [two, restoredFP, restoredSP, pc1, BitVec.add_assoc]
  have l2 : two.readReg64 .x30 = link := by simp [two, restoredFP, restoredSP]
  have step3 : Arm64.Step (program base) two final := by
    have actual := step_loaded (state := two) (by decide) third pc2 (by exact loaded) (by exact running)
    simpa [final, Arm64.Program.evalInst, Arm64.execInstWithSvc, l2] using actual
  have span32 : ProtectedAccesses P restoreScratchOut s := by
    intro access member lane fits
    simp [restoreScratchOut, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.State.readReg64, BitVec.add_assoc] at member
    rcases member with rfl | rfl
    · have h : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using frame (32 + lane) (by omega)
    · have h : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using frame (40 + lane) (by omega)
  have span16 : ProtectedAccesses P restoreArguments zero := by
    intro access member lane fits
    simp [restoreArguments, zero, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.State.readReg64, BitVec.add_assoc] at member
    rcases member with rfl | rfl
    · have h : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using frame (16 + lane) (by omega)
    · have h : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using frame (24 + lane) (by omega)
  have span0 : ProtectedAccesses P restoreFrame one := by
    intro access member lane fits
    simp [restoreFrame, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, sp1] at member
    rcases member with rfl | rfl
    · exact frame lane (by have h : lane < 8 := fits; omega)
    · have h : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using frame (8 + lane) (by omega)
  have c0 := ProtectedRetirement.of_step (by decide) pre pc loaded running (by exact running) step0 rfl
    (fetch_protected code (by decide) pc) span32
  have c1 := ProtectedRetirement.of_step (by decide) first pc0 (by exact loaded) (by exact running) (by exact running) step1 rfl
    (fetch_protected code (by decide) pc0) span16
  have c2 := ProtectedRetirement.of_step (by decide) second pc1 (by exact loaded) (by exact running) (by exact running) step2 rfl
    (fetch_protected code (by decide) pc1) span0
  have c3 := ProtectedRetirement.of_step (by decide) third pc2 (by exact loaded) (by exact running) (by exact running) step3 rfl
    (fetch_protected code (by decide) pc2) (by simp [ProtectedAccesses, dataAccesses])
  refine ⟨final, _, .more c0 rfl (.more c1 rfl (.more c2 rfl (.finish c3 (by simp [returnsTo, final])))),
    rfl, rfl, running, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, l2, ?_, ?_⟩
  case refine_7 =>
    intro i keep19 keep20 keep21 keep22 keep29 keep30
    change two.readReg64 (.gpr i) = s.readReg64 (.gpr i)
    simp [two, restoredFP, restoredSP, one, zero, Arm64.State.advancePC, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, keep19, keep20, keep21, keep22, keep29, keep30]
  case refine_8 =>
    have sq : zero.sp = s.sp := rfl
    have so : one.sp = s.sp := rfl
    have st : two.sp = s.sp+48#64 := rfl
    simp [encodeExitEvents, encodeSizeRestorePair, observation, timingInputs, measureEvent, restoreScratchOut,
      restoreArguments, restoreFrame, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, pc, pc0, pc1, pc2,
      sq, so, st] <;> repeat' first | apply And.intro | rfl
  all_goals
    first
    | change two.readReg64 .x0 = s.readReg64 .x0
    | change two.readReg64 .x19 = parent19
    | change two.readReg64 .x20 = parent20
    | change two.readReg64 .x21 = parent21
    | change two.readReg64 .x22 = parent22
    | change two.readReg64 .x29 = parent29
  all_goals simp (config := {decide := true}) [two, restoredFP, restoredSP, one, zero,
    Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x29, Arm64.Reg.x30]

end Rlp.ARM64
