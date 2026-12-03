import RlpProofs.ARM64.MeasurePath
import RlpProofs.WireLength

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

private def shiftAcc : Arm64.Instr := .bitfield .W64 .UBFM .x13 .x13 56 55
private def readDigit : Arm64.Instr := .ldr .W32 .B8 false .x0 (.PostIndex .x16 1)
private def addDigit : Arm64.Instr := .logicalShift .W64 .ORR .x13 .x13 .x0 .LSL 0
private def decrement : Arm64.Instr := .addSubImm .W64 .SUBS .x12 .x12 1 false
private def again : Arm64.Instr := .bCond .NE (-16)

private theorem sites : imageInstruction 0x114 = some shiftAcc ∧ imageInstruction 0x118 = some readDigit ∧
    imageInstruction 0x11c = some addDigit ∧ imageInstruction 0x120 = some decrement ∧
    imageInstruction 0x124 = some again := by decide +kernel

structure LengthIteration (P : Addr → Prop) (base ret : Addr) (s t : Arm64.State)
    (trace : List Event) (b : UInt8) : Prop where
  path : ProtectedPrefix P base ret s trace t
  count : trace.length = 5
  pc : t.pc = if s.readReg64 .x12 = 1 then base+0x128 else base+0x114
  acc : t.readReg64 .x13 = lengthByteStep (s.readReg64 .x13) b
  left : t.readReg64 .x12 = s.readReg64 .x12 - 1
  ptr : t.readReg64 .x16 = s.readReg64 .x16 + 1
  memory : t.mem = s.mem
  running : t.status = s.status
  sp : t.sp = s.sp
  saved : ∀ r : BitVec 5, r ∉ [0,12,13,16] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  vectors : t.vregs = s.vregs
  events : trace = digitEvents base s.sp (s.readReg64 .x16)

/-- One pass of the linked big-endian length loop, including the post-indexed
byte load, flag-setting subtraction and back edge. -/
theorem decode_length_iteration {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {byte : UInt8}
    (pc : s.pc = base+0x114) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) (inside : P (s.readReg64 .x16))
    (canRead : s.mem.canRead (s.readReg64 .x16) 1 = true)
    (value : s.mem.read8 (s.readReg64 .x16) = byte.toBitVec) :
    ∃ t trace, LengthIteration P base ret s t trace byte := by
  let a := (s.writeReg64 .x13 (s.readReg64 .x13 <<< 8)).advancePC
  let b := ((a.writeReg64 .x16 (s.readReg64 .x16 + 1)).writeReg64 .x0 (byte.toBitVec.zeroExtend 64)).advancePC
  let c := (b.writeReg64 .x13 (lengthByteStep (s.readReg64 .x13) byte)).advancePC
  let flags := (Arm64.AddWithCarry64 (s.readReg64 .x12) (~~~1#64) true).2
  let d := ((c.writeReg64 .x12 (s.readReg64 .x12 - 1)).setPState flags).advancePC
  let t := d.setPC (if s.readReg64 .x12 = 1 then base+0x128 else base+0x114)
  have pa : a.pc = base+0x118 := by simp [a,pc,BitVec.add_assoc]
  have pb : b.pc = base+0x11c := by simp [b,pa,BitVec.add_assoc]
  have pc' : c.pc = base+0x120 := by simp [c,pb,BitVec.add_assoc]
  have pd : d.pc = base+0x124 := by simp [d,pc',Arm64.State.setPState,BitVec.add_assoc]
  have ptr : a.readReg64 .x16 = s.readReg64 .x16 := by
    simp (config := {decide := true}) [a,Arm64.Reg.x13,Arm64.Reg.x16]
  have shifted : Arm64.Step (program base) s a := by
    have h := step_loaded (offset := 0x114) (by decide) sites.1 pc mapped running
    simpa (config := {decide := true}) [a,shiftAcc,Arm64.Program.evalInst,Arm64.execInstWithSvc,
      Arm64.execBitfield, Arm64.evalBitfield, Arm64.State.readReg,Arm64.State.writeReg] using h
  have digit : Arm64.Step (program base) a b := by
    have h := step_loaded (state := a) (offset := 0x118) (by decide) sites.2.1 pa mapped running
    have readA : a.mem.canRead (s.readReg64 .x16) 1 = true := canRead
    have digitA : a.mem.read8 (s.readReg64 .x16) = byte.toBitVec := value
    simpa (config := {decide := true}) [b,readDigit,Arm64.Program.evalInst,Arm64.execInstWithSvc,
      Arm64.execLdr,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode,Arm64.MemWidth.bytes,Arm64.Memory.readSized,Arm64.State.writeReg,
      ptr,readA,digitA] using h
  have masked : Arm64.Step (program base) b c := by
    have h := step_loaded (state := b) (offset := 0x11c) (by decide) sites.2.2.1 pb mapped running
    have source : b.readReg64 .x13 = s.readReg64 .x13 <<< 8 := by
      simp (config := {decide := true}) [b,a,Arm64.Reg.x13,Arm64.Reg.x0,Arm64.Reg.x16]
    have number : b.readReg64 .x0 = byte.toBitVec.zeroExtend 64 := by
      simp (config := {decide := true}) [b,Arm64.Reg.x0]
    simpa (config := {decide := true}) [c,addDigit,lengthByteStep,Arm64.Program.evalInst,
      Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      Arm64.State.readReg,Arm64.State.writeReg,source,number] using h
  have counter : c.readReg64 .x12 = s.readReg64 .x12 := by
    simp (config := {decide := true}) [c,b,a,Arm64.Reg.x12,Arm64.Reg.x16,Arm64.Reg.x13,Arm64.Reg.x0]
  have minus : Arm64.Step (program base) c d := by
    have h := step_loaded (state := c) (offset := 0x120) (by decide) sites.2.2.2.1 pc' mapped running
    have diff : (Arm64.AddWithCarry64 (s.readReg64 .x12) (18446744073709551614#64) true).1 =
        s.readReg64 .x12 - 1#64 := addWithCarry64_sub _ 1#64
    simpa (config := {decide := true}) [d,flags,decrement,Arm64.Program.evalInst,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.readReg,Arm64.State.writeReg,
      counter,diff] using h
  have zero : flags.z = (s.readReg64 .x12 == 1) := by
    change ((Arm64.AddWithCarry64 _ (~~~1#64) true).1 == 0) = _
    rw [addWithCarry64_sub]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun z => by simpa only [BitVec.sub_add_cancel,BitVec.zero_add] using congrArg (· + 1#64) z, fun z => by simp [z]⟩
  have back : Arm64.Step (program base) d t := by
    have h := step_loaded (state := d) (offset := 0x124) (by decide) sites.2.2.2.2 pd mapped running
    have flag : d.pstate.z = (s.readReg64 .x12 == 1) := zero
    by_cases last : s.readReg64 .x12 = 1
    · simpa [t,again,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.ConditionHolds,flag,last,
        Arm64.State.advancePC,pd,BitVec.add_assoc] using h
    · have notSame : s.readReg64 .x12 ≠ 1#64 := last
      have no : (s.readReg64 .x12 == 1#64) = false := beq_eq_false_iff_ne.mpr notSame
      simpa [t,again,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.ConditionHolds,flag,no,notSame,last,
        pd,BitVec.add_assoc] using h
  have ra := ProtectedRetirement.of_step (s := s) (t := a) (by decide) sites.1 pc mapped running running
    shifted (by rfl) (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses,shiftAcc,dataAccesses])
  have rb := ProtectedRetirement.of_step (s := a) (t := b) (by decide) sites.2.1 pa mapped running running
    digit (by rfl) (fetch_protected code (by decide) pa) (by
      intro access mem i hi
      simp [readDigit,dataAccesses] at mem
      subst access
      have z : i = 0 := by change i < 1 at hi; omega
      simpa [Arm64.evalAddrMode,z,ptr] using inside)
  have rc := ProtectedRetirement.of_step (s := b) (t := c) (by decide) sites.2.2.1 pb mapped running running
    masked (by rfl) (fetch_protected code (by decide) pb) (by simp [ProtectedAccesses,addDigit,dataAccesses])
  have rd := ProtectedRetirement.of_step (s := c) (t := d) (by decide) sites.2.2.2.1 pc' mapped running running
    minus (by rfl) (fetch_protected code (by decide) pc') (by simp [ProtectedAccesses,decrement,dataAccesses])
  have re := ProtectedRetirement.of_step (s := d) (t := t) (by decide) sites.2.2.2.2 pd mapped running running
    back (by rfl) (fetch_protected code (by decide) pd) (by simp [ProtectedAccesses,again,dataAccesses])
  have path := ProtectedPrefix.next (ret := ret) ra (by rfl) (.next rb (by rfl)
    (.next rc (by rfl) (.next rd (by rfl) (.next re (by rfl) (.empty _)))))
  refine ⟨t,_,⟨path,rfl,rfl,?_,?_,?_,rfl,rfl,rfl,?_,rfl,?_⟩⟩
  · simp (config := {decide := true}) [t,d,c,Arm64.Reg.x12,Arm64.Reg.x13]
  · simp (config := {decide := true}) [t,d,Arm64.Reg.x12]
  · simp (config := {decide := true}) [t,d,c,b,Arm64.Reg.x12,Arm64.Reg.x13,Arm64.Reg.x16,Arm64.Reg.x0]
  · intro r notUsed
    simp at notUsed
    by_cases zero : r = 31#5
    · subst r; simp [Arm64.State.readReg64]
    simp [zero,t,d,c,b,a,Arm64.Reg.x12,Arm64.Reg.x13,Arm64.Reg.x16,Arm64.Reg.x0,
      reg_write_gpr,notUsed.1,notUsed.2.1,notUsed.2.2.1,notUsed.2.2.2]

  · have observed : observation readDigit a = measureEvent a.pc a.sp [s.readReg64 .x16] := by
      have reads : (observation readDigit a).reads = [s.readReg64 .x16] := by
        simp [observation,readDigit,dataAccesses,Arm64.evalAddrMode,Arm64.MemWidth.bytes,ptr]
        change [s.readReg64 .x16+0] = [s.readReg64 .x16]
        simp
      change measureEvent a.pc a.sp (observation readDigit a).reads = _
      rw [reads]
    rw [observed]
    change [measureEvent s.pc s.sp,measureEvent a.pc s.sp [s.readReg64 .x16],measureEvent b.pc s.sp,
      measureEvent c.pc s.sp,measureEvent d.pc s.sp] = _
    simp [digitEvents,decodeStraight,pc,pa,pb,pc',pd,BitVec.add_assoc]

end Rlp.ARM64
