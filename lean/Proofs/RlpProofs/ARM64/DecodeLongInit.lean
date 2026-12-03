import RlpProofs.ARM64.DecodeLengthLoop
import RlpProofs.ARM64.DecodeLiteral

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384

private def initOps : List Arm64.Instr := [
  .addSubShift .W64 .ADD .x16 .x2 .x15 .LSL 0,
  .moveWide .W64 .MOVZ .x13 0 0,
  .logicalShift .W64 .ORR .x12 .xzr .x14 .LSL 0]

private theorem init_checked : CheckedFragment 0x108 initOps := by
  unfold initOps
  repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog s; cases s; exact ⟨rfl,rfl,rfl⟩)
    | decide +kernel

private def lengthState (s : Arm64.State) :=
  ((((s.writeReg64 .x16 (s.readReg64 .x2+s.readReg64 .x15)).advancePC.writeReg64 .x13 0).advancePC
    ).writeReg64 .x12 (s.readReg64 .x14)).advancePC

private theorem length_state (s : Arm64.State) (base : Addr) :
    executeFragment (program base) s initOps = lengthState s := by
  simp (config := {decide := true}) [executeFragment,initOps,lengthState,Arm64.Program.evalInst,Arm64.execInstWithSvc,
    Arm64.execMoveWide,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.evalAddSub,Arm64.State.readReg,
    Arm64.State.writeReg,Arm64.Reg.x13,Arm64.Reg.x14,Arm64.Reg.x16,Arm64.shiftVal,Arm64.shift64,unsigned_add_result]

/-- The length loop starts at zero with the public width and the address of
the first length byte. After its last fetch the accumulator equals the
reference's unbounded big-endian length. -/
theorem decode_long_length {P : Addr → Prop} {base ret source : Addr} {s : Arm64.State}
    (input : ByteArray) (pos width : Nat) (positive : 0 < width) (small : width ≤ 8) (room : pos+width ≤ input.size)
    (pc : s.pc = base+0x108) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (read : ∀ i, i < input.size → s.mem.canRead (source+BitVec.ofNat 64 i) 1 = true)
    (own : ∀ i, i < input.size → P (source+BitVec.ofNat 64 i)) (wire : BytesAt s.mem.read8 source 0 input)
    (baseReg : s.readReg64 .x2 = source) (startReg : s.readReg64 .x15 = BitVec.ofNat 64 pos)
    (widthReg : s.readReg64 .x14 = BitVec.ofNat 64 width) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 3+5*width ∧
      trace = decodeStraight (base+0x108) s.sp 3 ++ lengthEvents base s.sp source pos width ∧
      t.pc = base+0x128 ∧ (t.readReg64 .x13).toNat = EthLib.Serialization.Rlp.readBigEndian input pos width 0 room ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      ∀ r : BitVec 5, r ∉ [0,12,13,16] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have admitted : ∀ op ∈ initOps, instructionClass op = true ∧
      (∀ q, dataAccesses op q = []) ∧ (∀ q, returnsTo op q ret = false) := by
    intro op h
    simp only [initOps,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨events,head,count,_,headEvents⟩ := init_checked.trace (by decide) admitted pc mapped live code
  obtain ⟨_,_,_,after⟩ := init_checked.executes pc mapped live
  rw [length_state] at head after
  have uPC : (lengthState s).pc = base+0x114 := after
  have regs : (lengthState s).readReg64 .x12 = BitVec.ofNat 64 width ∧
      (lengthState s).readReg64 .x16 = source+BitVec.ofNat 64 pos ∧ (lengthState s).readReg64 .x13 = 0 := by
    simp [lengthState,Arm64.Reg.x12,Arm64.Reg.x13,Arm64.Reg.x16,baseReg,startReg,widthReg]
  obtain ⟨t,tail,path,length,tailEvents,atExit,val,_,_,mem,run,sp,v,kept⟩ := decode_length_loop base ret source input code own
    width positive small pos room (lengthState s) uPC mapped live read wire regs.1 regs.2.1
  have n : events.length = 3 := count
  refine ⟨t,_,head.append path,by simp [n,length],by rw [headEvents,tailEvents,←pc]; rfl,atExit,?_,mem,run,sp,v,?_⟩
  · rw [val,regs.2.2]
    exact readLengthWord_toNat input pos width room small
  · intro r h
    rw [kept r h]
    simp at h
    by_cases zr : r = 31#5
    · subst r; rfl
    simp [lengthState,Arm64.Reg.x12,Arm64.Reg.x13,Arm64.Reg.x16,reg_write_gpr,zr,h]

end Rlp.ARM64
