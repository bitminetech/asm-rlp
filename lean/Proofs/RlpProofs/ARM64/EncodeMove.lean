import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- A loaded MOVZ immediately materializes the recorded u16 constant in
the addressed GPR without accessing data memory. -/
theorem encode_movz {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (dst : BitVec 5) (imm : BitVec 16)
    (inside : off+4 ≤ imageBytes)
    (decoded : imageInstruction off = some (.moveWide .W64 .MOVZ (.gpr dst) imm 0))
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded s.mem) (running : s.status = .Running)
    (code : CodeProtected P base) :
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp]
      (s.writeReg64 (.gpr dst) (imm.zeroExtend 64)).advancePC := by
  let inst := Arm64.Instr.moveWide .W64 .MOVZ (.gpr dst) imm 0
  let out := (s.writeReg64 (.gpr dst) (imm.zeroExtend 64)).advancePC
  have small : off < 2^64 := by rw [imageBytes_eq] at inside; omega
  have step : Arm64.Step (program base) s out := by
    have actual := step_loaded small decoded pc loaded running
    simpa [inst, out, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, BitVec.shiftLeft_zero] using actual
  have active : out.status = .Running := by
    cases s
    exact running
  have checked := ProtectedRetirement.of_step (s := s) (t := out) small decoded pc loaded running
    active step rfl (fetch_protected code inside pc) (by simp [inst, ProtectedAccesses, dataAccesses])
  exact .next checked rfl (.empty _)

end Rlp.ARM64
