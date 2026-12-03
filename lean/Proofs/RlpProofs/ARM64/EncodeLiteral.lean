import RlpProofs.ARM64.EncodeEmitByte
import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

private def inspectByte : Arm64.Instr :=
  .ldr .W32 .B8 false .x5 (.Offset .x3 0#64)

/-- For a singleton leaf the actual LDRB inspects the only payload byte.
This is the byte read by the subsequent public RLP literal test. -/
theorem encode_literal_load {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x420#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (read : s.mem.canRead (s.readReg64 .x3) 1 = true) (owned : P (s.readReg64 .x3)) :
    let addr := s.readReg64 .x3
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp [addr]]
      (s.writeReg64 .x5 ((s.mem.read8 addr).zeroExtend 64)).advancePC := by
  let addr := s.readReg64 .x3
  let after := (s.writeReg64 .x5 ((s.mem.read8 addr).zeroExtend 64)).advancePC
  have decoded : imageInstruction 0x420 = some inspectByte := by decide +kernel
  have step : Arm64.Step (program base) s after := by
    have actual := step_loaded (by decide) decoded pc mapped live
    simpa [inspectByte, addr, after, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
      Arm64.checkRegSPAligned, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, Arm64.State.writeReg32, BitVec.truncate_eq_setWidth, read] using actual
  have allowed : ProtectedAccesses P inspectByte s := by
    intro access member lane fits
    simp [inspectByte, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes] at member
    subst access
    have zero : lane = 0 := by have : lane < 1 := fits; omega
    subst lane
    simpa only [BitVec.add_zero] using owned
  have one := ProtectedRetirement.of_step (by decide) decoded pc mapped live
    (by exact live) step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc) allowed
  have event : observation inspectByte s = measureEvent s.pc s.sp [addr] := by
    have reads : (observation inspectByte s).reads = [addr] := by
      simp [inspectByte, observation, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, addr]
      change [s.readReg64 .x3 + 0#64] = _
      rw [BitVec.add_zero]
    change measureEvent s.pc s.sp (observation inspectByte s).reads = _
    rw [reads]
  change ProtectedPrefix P base ret s [measureEvent s.pc s.sp [addr]] after
  rw [← event]
  exact .next one rfl (.empty _)

end Rlp.ARM64
