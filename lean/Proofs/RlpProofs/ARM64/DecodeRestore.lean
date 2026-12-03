import RlpProofs.ARM64.DecodeField
import RlpProofs.ARM64.DecodeBranch

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem read_after_jump (s : Arm64.State) (pc : Addr) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := by cases s; cases r <;> rfl

private def getBounds := Arm64.Instr.ldp .W64 false .x15 .x13 (.Offset .x17 8)
private def addBounds := Arm64.Instr.addSubShift .W64 .ADD .x8 .x15 .x13 .LSL 0

/-- A nested close reloads the parent's payload offset and length from its
initialized record before returning to the list-end comparison. -/
def restoreEvents (base sp items : Addr) (i : Nat) :=
  [measureEvent (base+0x1e4) sp,measureEvent (base+0x1e8) sp
    (measureByteRange (items+BitVec.ofNat 64 (slotOffset i+8)) 8 ++
     measureByteRange (items+BitVec.ofNat 64 (slotOffset i+16)) 8),
   measureEvent (base+0x1ec) sp,measureEvent (base+0x1f0) sp]

theorem decode_restore_parent {P : Addr → Prop} {base ret items : Addr} {s : Arm64.State}
    (rows : Array Record) (i : Nat) (inside : i < rows.size) (table : StoredRecords s.mem items rows)
    (pc : s.pc = base+0x1e4) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (records : s.readReg64 .x4 = items+24) (parent : s.readReg64 .x9 = BitVec.ofNat 64 i)
    (read : ∀ j ∈ [8,16], s.mem.canRead (items+BitVec.ofNat 64 (slotOffset i+j)) 8 = true)
    (own : ∀ j ∈ [8,16], ∀ lane, lane < 8 → P (items+BitVec.ofNat 64 (slotOffset i+j)+BitVec.ofNat 64 lane)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 4 ∧ trace = restoreEvents base s.sp items i ∧ t.pc = base+0x1b8 ∧
      t.readReg64 .x8 = BitVec.ofNat 64 (rows[i].offset+rows[i].length) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status ∧
      ∀ r : BitVec 5, r ∉ [8,13,15,17] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let addr := s.readReg64 .x4+(s.readReg64 .x9 <<< 5)
  let a := (s.writeReg64 .x17 addr).advancePC
  obtain ⟨one,apc⟩ := decode_index_parent (ret := ret) true pc mapped live code
  change a.pc = base+0x1e8 at apc
  have address : a.readReg64 .x17 = items+BitVec.ofNat 64 (slotOffset i) := by
    have reg : a.readReg64 .x17 = addr := by simp [a,Arm64.Reg.x17]
    exact reg.trans (parent_address records parent)
  have ptr0 : a.readReg64 .x17+8#64 = items+BitVec.ofNat 64 (slotOffset i+8) := by
    rw [address,BitVec.ofNat_add,BitVec.add_assoc]
  have ptr1 : (a.readReg64 .x17+8#64)+8#64 = items+BitVec.ofNat 64 (slotOffset i+16) := by
    rw [address,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have w0 : a.mem.canRead (a.readReg64 .x17+8#64) 8 = true := by rw [ptr0]; exact read 8 (by simp)
  have w1 : a.mem.canRead (a.readReg64 .x17+8#64+8#64) 8 = true := by rw [ptr1]; exact read 16 (by simp)
  have v0 : a.mem.read64 (a.readReg64 .x17+8#64) = BitVec.ofNat 64 rows[i].offset := by
    rw [ptr0]; exact Rlp.Layout.read_word_at (table i inside).2.1
  have v1 : a.mem.read64 (a.readReg64 .x17+8#64+8#64) = BitVec.ofNat 64 rows[i].length := by
    rw [ptr1]; exact Rlp.Layout.read_word_at (table i inside).2.2.1
  let b := ((a.writeReg64 .x15 (BitVec.ofNat 64 rows[i].offset)).writeReg64 .x13
    (BitVec.ofNat 64 rows[i].length)).advancePC
  have pair : imageInstruction 0x1e8 = some getBounds := by decide +kernel
  have got : Arm64.Step (program base) a b := by
    have h := step_loaded (by decide) pair apc mapped live
    simpa [b,getBounds,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execLdp,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.MemWidth.bytes,
      Arm64.Memory.readSized,Arm64.State.writeReg,w0,w1,v0,v1] using h
  have two := ProtectedRetirement.of_step (s := a) (t := b) (by decide) pair apc mapped live live got rfl
    (fetch_protected code (by decide) apc) (by
      intro access member lane hi
      simp [getBounds,dataAccesses,Arm64.evalAddrMode,Arm64.MemWidth.bytes] at member
      rcases member with rfl | rfl
      · change P (a.readReg64 .x17+8#64+BitVec.ofNat 64 lane)
        rw [ptr0]; exact own 8 (by simp) lane hi
      · change P (a.readReg64 .x17+8#64+8#64+BitVec.ofNat 64 lane)
        rw [ptr1]; exact own 16 (by simp) lane hi)
  have bpc : b.pc = base+0x1ec := by simp [b,apc,BitVec.add_assoc]
  have lo : b.readReg64 .x15 = BitVec.ofNat 64 rows[i].offset := by simp [b,Arm64.Reg.x13,Arm64.Reg.x15]
  have hi : b.readReg64 .x13 = BitVec.ofNat 64 rows[i].length := by simp [b,Arm64.Reg.x13]
  let c := (b.writeReg64 .x8 (BitVec.ofNat 64 (rows[i].offset+rows[i].length))).advancePC
  have add : imageInstruction 0x1ec = some addBounds := by decide +kernel
  have added : Arm64.Step (program base) b c := by
    have h := step_loaded (by decide) add bpc mapped live
    simpa [c,addBounds,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.evalAddSub,
      Arm64.shiftVal,Arm64.shift64,Arm64.State.readReg,Arm64.State.writeReg,
      unsigned_add_result,lo,hi,BitVec.ofNat_add] using h
  have three := ProtectedRetirement.of_step (s := b) (t := c) (by decide) add bpc mapped live live added rfl
    (fetch_protected code (by decide) bpc) (by simp [ProtectedAccesses,dataAccesses,addBounds])
  have computed : c.readReg64 .x8 = BitVec.ofNat 64 (rows[i].offset+rows[i].length) := by
    simp (config := {decide := true}) [c,Arm64.Reg.x8]
  have cpc : c.pc = base+0x1f0 := by simp [c,bpc,BitVec.add_assoc]
  have four := unconditional_branch (ret := ret) (off := 0x1f0) (-0x38) (by decide) (by decide +kernel) cpc mapped live code
  let t := c.setPC (c.pc+(-0x38))
  have path : ProtectedPrefix P base ret s _ t := one.append (.next two rfl (.next three rfl four))
  have output : t.readReg64 .x8 = _ := (read_after_jump c _ .x8).trans computed
  have mem : t.mem = s.mem := by simp [t,c,b,a,Arm64.State.setPC]
  refine ⟨t,_,path,rfl,?_,?_,output,mem,?_,?_,?_,?_⟩
  · change [measureEvent s.pc s.sp,
      measureEvent a.pc s.sp (measureByteRange (a.readReg64 .x17+8#64) 8 ++ measureByteRange ((a.readReg64 .x17+8#64)+8#64) 8),
      measureEvent b.pc s.sp,measureEvent c.pc s.sp] = _
    rw [ptr1,ptr0,pc,apc,bpc,cpc]; rfl
  · change c.pc+(-0x38) = _
    simp [cpc,BitVec.add_assoc]
  · rfl
  · rfl
  · rfl
  · intro r unused
    rw [show t.readReg64 (.gpr r) = c.readReg64 (.gpr r) from read_after_jump c _ _]
    simp at unused
    by_cases zr : r = 31#5
    · subst r; rfl
    · simp [c,b,a,Arm64.Reg.x8,Arm64.Reg.x13,Arm64.Reg.x15,Arm64.Reg.x17,
        reg_write_gpr,zr,unused.1,unused.2.1,unused.2.2.1,unused.2.2.2]

end Rlp.ARM64
