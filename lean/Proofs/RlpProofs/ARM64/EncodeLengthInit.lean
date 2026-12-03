import RlpProofs.ARM64.EncodeLengthIteration

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- The instruction preceding each length-digit loop converts its byte
width into the actual shift count, without reading or writing memory. -/
theorem EncodeLengthSite.init_counter (site : EncodeLengthSite)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {width : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 (site.head - 4))
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (x5 : s.readReg64 .x5 = BitVec.ofNat 64 width) :
    let next := (s.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 (8*width))).advancePC
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] next ∧
      next.pc = base + BitVec.ofNat 64 site.head ∧
      next.readReg64 (.gpr site.counter) = BitVec.ofNat 64 (8*width) := by
  let inst := Arm64.Instr.bitfield .W64 .UBFM (.gpr site.counter) .x5 61 60
  let next := (s.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 (8*width))).advancePC
  have decoded : imageInstruction (site.head - 4) = some inst := by cases site <;> decide +kernel
  have small : site.head - 4 < 2^64 := by cases site <;> decide
  have shift (dst src : Addr) :
      Arm64.evalBitfield .W64 .UBFM dst src 61 60 = src <<< (3 : Nat) := by
    simp (config := {decide := true}) [Arm64.evalBitfield]
  have widthTimes8 : s.readReg64 .x5 <<< (3 : Nat) = BitVec.ofNat 64 (8*width) := by
    rw [x5]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have physical : Arm64.Step (program base) s next := by
    have actual := step_loaded small decoded pc mapped live
    simpa [inst, next, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg,
      Arm64.State.writeReg, shift, widthTimes8] using actual
  have one := ProtectedRetirement.of_step (s := s) (t := next) small decoded pc mapped live
    (by exact live) physical rfl (fetch_protected code (by rw [imageBytes_eq]; cases site <;> decide) pc)
    (by simp [inst, ProtectedAccesses, dataAccesses])
  refine ⟨.next one rfl (.empty _), ?_, ?_⟩
  · cases site <;> simp [next, pc, EncodeLengthSite.head, BitVec.add_assoc] <;> rfl
  · cases site <;> simp [next, EncodeLengthSite.counter]

end Rlp.ARM64
