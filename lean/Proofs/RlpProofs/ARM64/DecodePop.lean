import RlpProofs.ARM64.DecodeField

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

private def distance := Arm64.Instr.addSubShift .W64 .SUB .x14 .x6 .x9 .LSL 0
private def restore := Arm64.Instr.logicalShift .W64 .ORR .x9 .xzr .x12 .LSL 0

def popEvents (base sp items : Addr) (i : Nat) :=
  let field := items+BitVec.ofNat 64 (slotOffset i+24)
  [measureEvent (base+0x1c8) sp,measureEvent (base+0x1cc) sp (measureByteRange field 8),
   measureEvent (base+0x1d0) sp,{ measureEvent (base+0x1d4) sp with writes := measureByteRange field 8 },
   measureEvent (base+0x1d8) sp]

/-- The five linked instructions close one open list. They load its backlink
before replacing it with the complete subtree record count. -/
theorem decode_pop_parent {P : Addr → Prop} {base ret items : Addr} {s : Arm64.State}
    (rows : Array Record) (i : Nat) (inside : i < rows.size) (table : StoredRecords s.mem items rows)
    (extent : slotOffset rows.size ≤ 2^64) (pc : s.pc = base+0x1c8)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base)
    (records : s.readReg64 .x4 = items+24) (size : s.readReg64 .x6 = BitVec.ofNat 64 rows.size)
    (parent : s.readReg64 .x9 = BitVec.ofNat 64 i)
    (read : s.mem.canRead (items+BitVec.ofNat 64 (slotOffset i+24)) 8 = true)
    (write : s.mem.canWrite (items+BitVec.ofNat 64 (slotOffset i+24)) 8 = true)
    (own : ∀ j, j < 8 → P (items+BitVec.ofNat 64 (slotOffset i+24)+BitVec.ofNat 64 j)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 5 ∧ trace = popEvents base s.sp items i ∧ t.pc = base+0x1dc ∧
      t.readReg64 .x9 = BitVec.ofNat 64 rows[i].items ∧ t.status = .Running ∧
      t.mem = putWord s.mem items (slotOffset i+24) (rows.size-i) ∧ (program base).CodeLoaded t.mem ∧
      StoredRecords t.mem items (rows.modify i fun r => {r with items := rows.size-i}) ∧
      t.sp = s.sp ∧ t.vregs = s.vregs ∧ ∀ r : BitVec 5, r ∉ [9,12,14,17] →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let addr := s.readReg64 .x4+(s.readReg64 .x9 <<< 5)
  let a := (s.writeReg64 .x17 addr).advancePC
  have ⟨one,atRead⟩ := decode_index_parent (ret := ret) false pc mapped live code
  change a.pc = base+0x1cc at atRead
  have address : a.readReg64 .x17 + 24 = items+BitVec.ofNat 64 (slotOffset i+24) := by
    have reg : a.readReg64 .x17 = addr := by simp [a,Arm64.Reg.x17]
    rw [reg]
    rw [show addr = items+BitVec.ofNat 64 (slotOffset i) from parent_address records parent,
      BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  let b := readWordResult a 12 17 24
  have two := decode_read_link (ret := ret) atRead mapped live code (by rw [address]; exact read) (by
    rw [address]; exact own)
  have bpc : b.pc = base+0x1d0 := by simp [b,readWordResult,atRead,BitVec.add_assoc]
  have bs : b.readReg64 .x6 = s.readReg64 .x6 := by
    simp (config := {decide := true}) [b,a,readWordResult,Arm64.Reg.x6,Arm64.Reg.x17]
  have bi : b.readReg64 .x9 = s.readReg64 .x9 := by
    simp (config := {decide := true}) [b,a,readWordResult,Arm64.Reg.x9,Arm64.Reg.x17]
  have back : b.readReg64 .x12 = BitVec.ofNat 64 rows[i].items := by
    simp (config := {decide := true}) [b,readWordResult,Arm64.Reg.x12]
    change a.mem.read64 (a.readReg64 .x17+24) = _
    rw [address]; exact Rlp.Layout.read_word_at (table i inside).2.2.2
  let dist := s.readReg64 .x6-s.readReg64 .x9
  let c := (b.writeReg64 .x14 dist).advancePC
  have site : imageInstruction 0x1d0 = some distance := by decide +kernel
  have subtract : Arm64.Step (program base) b c := by
    have h := step_loaded (by decide) site bpc mapped live
    simpa [c,dist,distance,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.evalAddSub,
      Arm64.shiftVal,Arm64.shift64,Arm64.State.readReg,Arm64.State.writeReg,bs,bi,addWithCarry64_sub] using h
  have three := ProtectedRetirement.of_step (s := b) (t := c) (by decide) site bpc mapped live live subtract rfl
    (fetch_protected code (by decide) bpc) (by simp [ProtectedAccesses,dataAccesses,distance])
  have atWrite : c.pc = base+0x1d4 := by simp [c,bpc,BitVec.add_assoc]
  have ca : c.readReg64 .x17+24 = items+BitVec.ofNat 64 (slotOffset i+24) := by
    have reg : c.readReg64 .x17 = a.readReg64 .x17 := by
      simp (config := {decide := true}) [c,b,readWordResult,Arm64.Reg.x14,Arm64.Reg.x17]
    rw [reg,address]
  have dval : c.readReg64 .x14 = BitVec.ofNat 64 (rows.size-i) := by
    have eq : c.readReg64 .x14 = dist := by simp [c,Arm64.Reg.x14]
    rw [eq]
    unfold dist
    rw [size,parent]
    have ns : rows.size < 2^64 := by unfold slotOffset at extent; omega
    have small : i < 2^64 := by omega
    have le : BitVec.ofNat 64 i ≤ BitVec.ofNat 64 rows.size := by
      change i % (2^64) ≤ rows.size % (2^64)
      rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt ns]
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le le]
    change rows.size % (2^64) - i % (2^64) = (rows.size - i) % (2^64)
    rw [Nat.mod_eq_of_lt ns,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (show rows.size-i < 2^64 by omega)]
  obtain ⟨four,kept⟩ := decode_save_count (ret := ret) atWrite mapped live code
    (by rw [ca]; exact write) (by rw [ca]; exact own)
  let mem := c.mem.write64 (c.readReg64 .x17+24) (c.readReg64 .x14)
  let d := (c.setMem mem).advancePC
  have dpc : d.pc = base+0x1d8 := by simp [d,Arm64.State.setMem,atWrite,BitVec.add_assoc]
  have stay : d.readReg64 .x12 = b.readReg64 .x12 := by
    simp (config := {decide := true}) [d,c,Arm64.Reg.x14,Arm64.Reg.x12]
  let t := (d.writeReg64 .x9 (d.readReg64 .x12)).advancePC
  have mov : imageInstruction 0x1d8 = some restore := by decide +kernel
  have last : Arm64.Step (program base) d t := by
    have h := step_loaded (by decide) mov dpc kept live
    simpa [t,restore,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execLogicalShift,
      Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Arm64.State.readReg,Arm64.State.writeReg] using h
  have five := ProtectedRetirement.of_step (s := d) (t := t) (by decide) mov dpc kept live live last rfl
    (fetch_protected code (by decide) dpc) (by simp [ProtectedAccesses,dataAccesses,restore])
  have path := (one.append two).append (.next three rfl (four.append (.next five rfl (.empty _))))
  have memory : t.mem = putWord s.mem items (slotOffset i+24) (rows.size-i) := by
    change c.mem.write64 _ _ = _
    rw [ca,dval]; rfl
  refine ⟨t,_,path,rfl,by
    change [measureEvent s.pc s.sp,measureEvent a.pc s.sp (measureByteRange (a.readReg64 .x17+24) 8),
      measureEvent b.pc s.sp,{measureEvent c.pc s.sp with writes := measureByteRange (c.readReg64 .x17+24) 8},
      measureEvent d.pc s.sp] = _
    simp only [popEvents,pc,atRead,bpc,atWrite,dpc,address,ca],by simp [t,dpc,BitVec.add_assoc],?_,live,memory,kept,
    memory.symm ▸ table.close i inside extent,rfl,rfl,?_⟩
  · simpa [t,Arm64.Reg.x9] using stay.trans back
  · intro r unused
    simp at unused
    by_cases zr : r = 31#5
    · subst r; rfl
    · simp [t,d,c,b,a,readWordResult,Arm64.Reg.x9,Arm64.Reg.x12,Arm64.Reg.x14,Arm64.Reg.x17,
        reg_write_gpr,zr,unused.1,unused.2.1,unused.2.2.1,unused.2.2.2]

end Rlp.ARM64
