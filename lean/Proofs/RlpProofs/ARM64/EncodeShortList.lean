import RlpProofs.ARM64.EncodeShortBytes

namespace Rlp.ARM64
open Crypto.ARM64.Imported Rlp.Layout

def encodeShortListEvents (base sp out : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x4ac#64) sp, encodeByteEvent (base+0x4b0#64) sp out, measureEvent (base+0x4b4#64) sp]

/-- After testing a short list's measured size, the native list branch
emits exactly the one-byte canonical list header. -/
theorem encode_short_list_write {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {payload : Nat} (short : payload < 56) (total : s.readReg64 .x4 = BitVec.ofNat 64 (payload+1))
    (pc : s.pc = base + 0x4ac#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (write : s.mem.canWrite (s.readReg64 .x11) 1 = true) (owns : P (s.readReg64 .x11)) :
    let headerByte := UInt8.ofNat (payload + 1 + 0xbf)
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 3 ∧
      after.pc = base + 0x4fc#64 ∧ (program base).CodeLoaded after.mem ∧ after.status = .Running ∧
      after.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      ByteDelta s.mem after.mem (s.readReg64 .x11) ⟨#[headerByte]⟩ ∧
      CopyKeepsLoop s after ∧ (∀ a n, after.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeShortListEvents base s.sp (s.readReg64 .x11) := by
  let value := s.readReg64 .x4 + 0xbf#64
  let byte := value.truncate 8
  let formed := (s.writeReg64 .x5 value).advancePC
  let addr := s.readReg64 .x11
  let stored := ((formed.setMem (s.mem.write8 addr byte)).writeReg64 .x11 (addr + 1#64)).advancePC
  let after := stored.setPC (base + 0x4fc#64)
  obtain ⟨step, loaded, _⟩ := EncodePrefixSite.shortList.retire (ret := ret) pc mapped running code write owns
  have here : stored.pc = base + 0x4b4#64 := by
    simp [stored, formed, Arm64.State.setMem, pc, BitVec.add_assoc]
  have branch := unconditional_branch (s := stored) (ret := ret) 0x48#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) here loaded (by exact running) code
  have next : stored.pc + 0x48#64 = base + 0x4fc#64 := by rw [here, BitVec.add_assoc]; rfl
  rw [next] at branch
  have exactByte : byte = (UInt8.ofNat (payload+1+0xbf)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have noWrap : payload+1+0xbf < 2^64 := by omega
    simp [byte, value, total, BitVec.toNat_add, Nat.mod_eq_of_lt (show payload+1 < 2^64 by omega),
      Nat.mod_eq_of_lt noWrap, BitVec.truncate_eq_setWidth, UInt8.toBitVec, UInt8.ofNat]
  have memFact (q : Arm64.State) (mem : Arm64.Memory) (next : Addr) (c : Addr) :
      let final := (((q.setMem mem).writeReg64 .x11 c).advancePC).setPC next
      final.mem = mem ∧ final.status = q.status ∧ final.readReg64 .x11 = c := by
    refine ⟨rfl, rfl, ?_⟩
    change ((q.setMem mem).writeReg64 .x11 c).readReg64 .x11 = c
    simp [Arm64.Reg.x11]
  obtain ⟨memory, status, cursor⟩ := memFact formed (s.mem.write8 addr byte) (base + 0x4fc#64) (addr + 1#64)
  have byteEffect : ByteDelta s.mem after.mem addr ⟨#[UInt8.ofNat (payload + 1 + 0xbf)]⟩ := by
    have mem : after.mem = (s.mem.write8 addr byte) := memory
    rw [mem, exactByte]
    exact ByteDelta.byte _ _ _
  have mappedAfter : (program base).CodeLoaded after.mem := by
    have mem : after.mem = stored.mem := memory
    exact mem.symm ▸ loaded
  have keeps1 : CopyKeepsLoop s formed :=
    (copy_loop_write_kept s 5 _ (by decide)).trans (copy_loop_advance_kept _)
  have keeps2 : CopyKeepsLoop formed stored :=
    ((copy_loop_mem_kept formed _).trans (copy_loop_write_kept _ 11 _ (by decide))).trans
      (copy_loop_advance_kept _)
  have keeps3 : CopyKeepsLoop stored after := copy_loop_pc_kept _ _
  refine ⟨after, _, step.append branch, rfl, rfl, mappedAfter, status.trans running, cursor,
    byteEffect, (keeps1.trans keeps2).trans keeps3, ?_, ?_, ?_⟩
  · intro a n
    rw [show after.mem = _ from memory]
    exact canWrite_writeSized s.mem .B8 addr value a n
  · intro a n read
    rw [show after.mem = _ from memory]
    exact canRead_write8 _ _ _ _ _ read
  · have stack : stored.sp = s.sp := keeps2.stack.trans keeps1.stack
    simp only [encodeShortListEvents, pc, here, stack, BitVec.add_assoc, List.cons_append, List.nil_append] <;> rfl

end Rlp.ARM64
