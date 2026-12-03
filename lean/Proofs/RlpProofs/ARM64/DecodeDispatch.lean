import RlpProofs.ARM64.DecodeCompare

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Baseline (Event)

set_option maxRecDepth 16384

private def bytesLeft : Arm64.Instr := .addSubShift .W64 .SUB .x11 .x8 .x7 .LSL 0
private def prefixByte : Arm64.Instr := .ldr .W32 .B8 false .x12 (.RegOffset .x2 .x7 .UXTX 0)

/-- Decode reads precisely the current prefix byte, computes the bytes left
in the innermost list, then dispatches literals and prefixed items. -/
theorem decode_dispatch {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x38) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (own : P (s.readReg64 .x2 + s.readReg64 .x7))
    (read : s.mem.canRead (s.readReg64 .x2 + s.readReg64 .x7) 1 = true) :
    let addr := s.readReg64 .x2 + s.readReg64 .x7
    let byte := s.mem.read8 addr
    ∃ t, ProtectedPrefix P base ret s
        [measureEvent (base+0x38) s.sp,measureEvent (base+0x3c) s.sp [addr],
         measureEvent (base+0x40) s.sp,measureEvent (base+0x44) s.sp] t ∧
      t.pc = (if byte.toNat < 128 then base+0x48 else base+0x64) ∧
      t.readReg64 .x11 = s.readReg64 .x8 - s.readReg64 .x7 ∧ t.readReg64 .x12 = byte.zeroExtend 64 ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ nonvolatile t = nonvolatile s ∧
      ∀ r : BitVec 5, r ∉ [11,12] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let addr := s.readReg64 .x2 + s.readReg64 .x7
  let byte := s.mem.read8 addr
  let a := (s.writeReg64 .x11 (s.readReg64 .x8 - s.readReg64 .x7)).advancePC
  let b := (a.writeReg64 .x12 (byte.zeroExtend 64)).advancePC
  have apc : a.pc = base+0x3c := by simp [a,pc,BitVec.add_assoc]
  have bpc : b.pc = base+0x40 := by simp [b,apc,BitVec.add_assoc]
  have baseReg : a.readReg64 .x2 = s.readReg64 .x2 := by simp [a,Arm64.Reg.x11,Arm64.Reg.x2]
  have cursor : a.readReg64 .x7 = s.readReg64 .x7 := by simp [a,Arm64.Reg.x11,Arm64.Reg.x7]
  have aStep : Arm64.Step (program base) s a := by
    have h := step_loaded (offset := 0x38) (by decide) (by decide +kernel : imageInstruction 0x38 = some bytesLeft)
      pc mapped live
    simpa [a,bytesLeft,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.evalAddSub,Arm64.State.readReg,
      Arm64.State.writeReg,Arm64.shiftVal,Arm64.shift64,addWithCarry64_sub] using h
  have amem : a.mem = s.mem := rfl
  have bStep : Arm64.Step (program base) a b := by
    have h := step_loaded (offset := 0x3c) (by decide) (by decide +kernel : imageInstruction 0x3c = some prefixByte)
      apc mapped live
    simpa [b,addr,byte,prefixByte,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.extendVal,Arm64.MemWidth.bytes,
      Arm64.Memory.readSized,Arm64.State.writeReg,Arm64.State.writeReg32,BitVec.truncate_eq_setWidth,
      baseReg,cursor,amem,read] using h
  have one := ProtectedRetirement.of_step (s := s) (t := a) (by decide)
    (by decide +kernel : imageInstruction 0x38 = some bytesLeft) pc mapped live live aStep rfl
    (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses,dataAccesses,bytesLeft])
  have two := ProtectedRetirement.of_step (s := a) (t := b) (by decide)
    (by decide +kernel : imageInstruction 0x3c = some prefixByte) apc mapped live live bStep rfl
    (fetch_protected code (by decide) apc) (by
      simpa [ProtectedAccesses,dataAccesses,prefixByte,Arm64.evalAddrMode,Arm64.extendVal,
        Arm64.MemWidth.bytes,baseReg,cursor] using own)
  let rhs := CompareOperand.imm 128
  have branch := compare_branch (s := b) (ret := ret) (off := 0x40) 12 rhs .ge 0x20
    (by decide) (by decide +kernel) (by decide +kernel) bpc mapped live code
  let t := (comparedState b 12 rhs).setPC
    (if UnsignedTest.ge.test (b.readReg64 (.gpr 12)) (rhs.value b) then b.pc+4+0x20 else b.pc+8)
  have first : observation bytesLeft s = measureEvent (base+0x38) s.sp := by rw [← pc]; rfl
  have second : observation prefixByte a = measureEvent (base+0x3c) s.sp [addr] := by
    have fetch : (observation prefixByte a).reads = [addr] := by
      simp [observation,prefixByte,dataAccesses,Arm64.evalAddrMode,Arm64.extendVal,
        Arm64.MemWidth.bytes,baseReg,cursor]
      change [s.readReg64 .x2+s.readReg64 .x7+0] = [addr]
      simp [addr]
    change measureEvent a.pc s.sp (observation prefixByte a).reads = _
    rw [fetch,apc]
  have tail : ProtectedPrefix P base ret b [measureEvent (base+0x40) s.sp,measureEvent (base+0x44) s.sp] t := by
    have next : b.pc+4 = base+0x44 := by simp [bpc,BitVec.add_assoc]
    change ProtectedPrefix _ _ _ b [measureEvent b.pc s.sp,measureEvent (b.pc+4) s.sp] t at branch
    rw [next,bpc] at branch
    exact branch
  have value : b.readReg64 (.gpr 12) = byte.zeroExtend 64 := by simp [b,Arm64.Reg.x12]
  refine ⟨t,?_,?_,?_,?_,rfl,live,rfl,rfl,?_,?_⟩
  · rw [← first,← second]
    exact .next one rfl (.next two rfl tail)
  · change (if _ then b.pc+4+0x20 else b.pc+8) = _
    rw [value,bpc]
    have cmp : UnsignedTest.ge.test (byte.zeroExtend 64) (rhs.value b) = decide (128 ≤ byte.toNat) := by
      change decide ((128#64).toNat ≤ (byte.zeroExtend 64).toNat) = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := byte.isLt; omega : byte.toNat < 2^64)]
      rfl
    rw [cmp]
    change (if decide (128 ≤ byte.toNat) then base+0x40+4+0x20 else base+0x40+8) =
      (if byte.toNat < 128 then base+0x48 else base+0x64)
    by_cases small : byte.toNat < 128
    · simp [small,show ¬128 ≤ byte.toNat by omega,BitVec.add_assoc]
    · simp [small,show 128 ≤ byte.toNat by omega,BitVec.add_assoc]
  · simp (config := {decide := true}) [t,comparedState,b,a,Arm64.Reg.x11,Arm64.Reg.x12]
  · exact value
  · simp (config := {decide := true}) [t,comparedState,b,a]
  · intro r notChanged
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at notChanged
    by_cases zr : r = 31#5
    · subst r; rfl
    · have n11 : r ≠ 11#5 := notChanged.1
      have n12 : r ≠ 12#5 := notChanged.2
      simp [t,comparedState,b,a,reg_write_gpr,zr,Arm64.Reg.x11,Arm64.Reg.x12,n11,n12]

end Rlp.ARM64
