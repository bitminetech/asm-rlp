import RlpProofs.ARM64.DecodeTable

set_option maxRecDepth 16384

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

/-- Publishing the two header words establishes the ABI layout, preserving
the capacity word and all previously constructed records. -/
theorem StoredRecords.publish {m : Arm64.Memory} {items : Region} {rs : Array Record}
    (layout : StoredRecords m items.base rs) (sized : Sized m.read8 items)
    (room : slotOffset rs.size ≤ items.bytes) :
    ItemsAt (writePair m (items.base+8) 24 (BitVec.ofNat 64 rs.size)).read8 items 24 rs := by
  have limit : items.bytes < 2^64 := sized.2.2.2.1
  have count : rs.size < 2^64 := by unfold slotOffset at room; omega
  have equal : writePair m (items.base+8) 24 (BitVec.ofNat 64 rs.size) =
      putWord (putWord m items.base 8 24) items.base 16 rs.size := by
    unfold writePair putWord
    simp [BitVec.add_assoc]
  rw [equal]
  have header := sized.2.2.2
  have kept : WordAt (putWord (putWord m items.base 8 24) items.base 16 rs.size).read8
      items.base 0 items.bytes := by
    apply keepWord _ _ _ (by decide) (by decide) (by decide)
    exact keepWord _ _ header (by decide) (by decide) (by decide)
  refine ⟨⟨⟨sized.1,sized.2.1,sized.2.2.1,kept⟩,by decide,by decide,room,?_,putWord_at _ _ _ _ count⟩,?_⟩
  · apply keepWord _ _ _ (by decide) (by decide) (by decide)
    exact putWord_at _ _ _ _ (by decide)
  · intro i
    have fields := layout i.val i.isLt
    have preserve (pos v : Nat) (lower : 24 ≤ pos) (upper : pos+8 ≤ 2^64)
        (h : WordAt m.read8 items.base pos v) :
        WordAt (putWord (putWord m items.base 8 24) items.base 16 rs.size).read8 items.base pos v := by
      apply keepWord _ _ _ upper (by decide) (by omega)
      exact keepWord _ _ h upper (by decide) (by omega)
    have index := i.isLt
    change RecordAt _ _ (slotOffset i.val) _
    refine ⟨preserve _ _ ?_ ?_ fields.1,preserve _ _ ?_ ?_ fields.2.1,
      preserve _ _ ?_ ?_ fields.2.2.1,preserve _ _ ?_ ?_ fields.2.2.2⟩ <;> unfold slotOffset at * <;> omega

/-- The final MOV/STP pair publishes offset 24 and the record count before
the success epilogue. Both stores are derived from the linked instruction. -/
def publishEvents (base sp items : Addr) :=
  [measureEvent (base+0x1f4) sp,pairStoreEvent (base+0x1f8) sp (items+8)]

theorem decode_publish_header {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x1f4) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base)
    (write : ∀ delta ∈ [0,8], s.mem.canWrite (s.readReg64 .x1+8+delta) 8 = true)
    (owned : ∀ delta ∈ [0,8], ∀ j, j < 8 → P (s.readReg64 .x1+8+delta+BitVec.ofNat 64 j)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 2 ∧ trace = publishEvents base s.sp (s.readReg64 .x1) ∧ t.pc = base+0x1fc ∧
      t.mem = writePair s.mem (s.readReg64 .x1+8) 24 (s.readReg64 .x6) ∧
      (program base).CodeLoaded t.mem ∧ t.status = .Running ∧ nonvolatile t = nonvolatile s ∧
      t.sp = s.sp ∧ t.vregs = s.vregs := by
  let i := Arm64.Instr.moveWide .W64 .MOVZ .x12 24 0
  let a := (s.writeReg64 .x12 24).advancePC
  have site : imageInstruction 0x1f4 = some i := by decide +kernel
  have h := step_loaded (by decide) site pc mapped live
  have one : Arm64.Step (program base) s a := by
    simpa [i,a,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.State.writeReg] using h
  have chk := ProtectedRetirement.of_step (s := s) (t := a) (by decide) site pc mapped live live one rfl
    (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses,dataAccesses,i])
  have apc : a.pc = base+0x1f8 := by simp [a,pc,BitVec.add_assoc]
  have addr : a.readReg64 (.gpr 1) = s.readReg64 .x1 := by simp [a,Arm64.Reg.x1,Arm64.Reg.x12]
  obtain ⟨last,keptCode⟩ := decode_pair_store (s := a) (ret := ret) (off := 0x1f8) 12 6 1 8
    (by decide) (by decide +kernel) apc mapped live code (by rw [addr]; exact write)
    (by rw [addr]; exact owned)
  refine ⟨_,_,ProtectedPrefix.next chk rfl last,rfl,?_,?_,?_,keptCode,live,?_,rfl,rfl⟩
  · change [measureEvent s.pc s.sp,pairStoreEvent a.pc s.sp (a.readReg64 (.gpr 1)+8)] = _
    rw [pc,apc,addr]; rfl
  · change a.pc+4 = _
    simp [apc,BitVec.add_assoc]
  · change writePair _ _ _ _ = _
    simp [a,Arm64.Reg.x1,Arm64.Reg.x6,Arm64.Reg.x12]
  · simp (config := {decide := true}) [a]

end Rlp.ARM64
