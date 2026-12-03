import RlpProofs.ARM64.DecodeBranch

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- Immediate additions and subtractions used for RLP extent arithmetic.
Non-flag-setting instructions leave every other register and flag unchanged. -/
theorem scalar_imm {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (sub : Bool) (dst src : BitVec 5) (imm : BitVec 12)
    (inside : off+4 ≤ imageBytes)
    (site : imageInstruction off = some (.addSubImm .W64 (if sub then .SUB else .ADD) (.gpr dst) (.gpr src) imm false))
    (pc : s.pc = base+BitVec.ofNat 64 off) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let x := s.readReg64 (.gpr src)
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] (s.writeReg64 (.gpr dst)
      (if sub then x-imm.zeroExtend 64 else x+imm.zeroExtend 64)).advancePC := by
  have small : imageBytes < 2^64 := by decide
  let t := (s.writeReg64 (.gpr dst) (if sub then s.readReg64 (.gpr src)-imm.zeroExtend 64
    else s.readReg64 (.gpr src)+imm.zeroExtend 64)).advancePC
  have actual := step_loaded (by omega) site pc mapped live
  have step : Arm64.Step (program base) s t := by
    cases sub <;> simpa [t,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,Arm64.State.readReg,Arm64.State.writeReg,unsigned_add_result,addWithCarry64_sub] using actual
  have checked := ProtectedRetirement.of_step (s := s) (t := t) (by omega) site pc mapped live live step rfl
    (fetch_protected code inside pc) (by simp [ProtectedAccesses,dataAccesses])
  exact .next checked rfl (.empty _)

theorem scalar_add {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (dst x y : BitVec 5) (inside : off+4 ≤ imageBytes)
    (site : imageInstruction off = some (.addSubShift .W64 .ADD (.gpr dst) (.gpr x) (.gpr y) .LSL 0))
    (pc : s.pc = base+BitVec.ofNat 64 off) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] (addWordResult s dst x y) := by
  have small : imageBytes < 2^64 := by decide
  have step := addWord_step (by omega) site pc mapped live
  have checked := ProtectedRetirement.of_step (s := s) (t := addWordResult s dst x y) (by omega)
    site pc mapped live live step rfl (fetch_protected code inside pc) (by simp [ProtectedAccesses,dataAccesses])
  exact .next checked rfl (.empty _)

/-- An indexed byte load used for singleton canonicality and long length
validation. Reads exactly the reported wire address. -/
theorem scalar_byte {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (dst ptr ix : BitVec 5) (inside : off+4 ≤ imageBytes)
    (site : imageInstruction off = some (.ldr .W32 .B8 false (.gpr dst) (.RegOffset (.gpr ptr) (.gpr ix) .UXTX 0)))
    (pc : s.pc = base+BitVec.ofNat 64 off) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (read : s.mem.canRead (s.readReg64 (.gpr ptr)+s.readReg64 (.gpr ix)) 1 = true)
    (own : P (s.readReg64 (.gpr ptr)+s.readReg64 (.gpr ix))) :
    let addr := s.readReg64 (.gpr ptr)+s.readReg64 (.gpr ix)
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp [addr]]
      (s.writeReg64 (.gpr dst) ((s.mem.read8 addr).zeroExtend 64)).advancePC := by
  have small : imageBytes < 2^64 := by decide
  let addr := s.readReg64 (.gpr ptr)+s.readReg64 (.gpr ix)
  let t := (s.writeReg64 (.gpr dst) ((s.mem.read8 addr).zeroExtend 64)).advancePC
  let i := Arm64.Instr.ldr .W32 .B8 false (.gpr dst) (.RegOffset (.gpr ptr) (.gpr ix) .UXTX 0)
  have step : Arm64.Step (program base) s t := by
    have h := step_loaded (by omega) site pc mapped live
    simpa [t,addr,i,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.extendVal,Arm64.MemWidth.bytes,
      Arm64.Memory.readSized,Arm64.State.writeReg,Arm64.State.writeReg32,BitVec.truncate_eq_setWidth,read] using h
  have checked := ProtectedRetirement.of_step (s := s) (t := t) (by omega) site pc mapped live live step rfl
    (fetch_protected code inside pc) (by simpa [ProtectedAccesses,dataAccesses,Arm64.evalAddrMode,
      Arm64.extendVal,Arm64.MemWidth.bytes] using own)
  have e : observation i s = measureEvent s.pc s.sp [addr] := by
    have reads : (observation i s).reads = [addr] := by
      simp [i,observation,dataAccesses,Arm64.evalAddrMode,Arm64.extendVal,Arm64.MemWidth.bytes]
      change [addr+0] = [addr]
      simp
    change measureEvent s.pc s.sp (observation i s).reads = _
    rw [reads]
  change ProtectedPrefix P base ret s [measureEvent s.pc s.sp [addr]] t
  rw [←e]
  exact .next checked rfl (.empty _)

end Rlp.ARM64
