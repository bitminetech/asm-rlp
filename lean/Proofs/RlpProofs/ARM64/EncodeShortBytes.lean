import RlpProofs.ARM64.EncodePrefix
import RlpProofs.ARM64.EncodeCopyLoop
import RlpProofs.ARM64.EncodeByteDelta

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
def encodeShortBytesHeaderEvents (base sp out : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x43c#64) sp, encodeByteEvent (base+0x440#64) sp out,
    measureEvent (base+0x444#64) sp]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
/-- A classified short byte string emits its exact 0x80-biased prefix
before entering the real copy loop with source and length untouched. -/
theorem encode_short_bytes_enter_copy {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {len : Nat} (short : len < 56) (length : s.readReg64 .x4 = BitVec.ofNat 64 len)
    (pc : s.pc = base + 0x43c#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (write : s.mem.canWrite (s.readReg64 .x11) 1 = true) (own : P (s.readReg64 .x11)) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 3 ∧
      after.pc = base + 0x474#64 ∧ (program base).CodeLoaded after.mem ∧ after.status = .Running ∧
      after.readReg64 .x4 = s.readReg64 .x4 ∧ after.readReg64 .x3 = s.readReg64 .x3 ∧
      after.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
      after.mem = s.mem.write8 (s.readReg64 .x11) (UInt8.ofNat (len+0x80)).toBitVec ∧
      CopyKeepsLoop s after ∧ trace = encodeShortBytesHeaderEvents base s.sp (s.readReg64 .x11) := by
  let raw := s.readReg64 .x4 + 0x80#64
  let byte := raw.truncate 8
  let formed := (s.writeReg64 .x5 raw).advancePC
  let addr := s.readReg64 .x11
  let stored := ((formed.setMem (s.mem.write8 addr byte)).writeReg64 .x11 (addr + 1#64)).advancePC
  let after := stored.setPC (base + 0x474#64)
  obtain ⟨head, kept, _⟩ := EncodePrefixSite.shortBytes.retire (ret := ret) pc mapped running code write own
  have atJump : stored.pc = base + 0x444#64 := by
    simp [stored, formed, Arm64.State.setMem, pc, BitVec.add_assoc]
  have tail := unconditional_branch (s := stored) (ret := ret) 0x30#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) atJump kept (by exact running) code
  have jump : stored.pc + 0x30#64 = base + 0x474#64 := by rw [atJump, BitVec.add_assoc]; rfl
  rw [jump] at tail
  have projected (q : Arm64.State) (m : Arm64.Memory) (cursor : Addr) :
      let next := ((q.setMem m).writeReg64 .x11 cursor).setPC (base + 0x474#64)
      next.mem = m ∧ next.status = q.status ∧ next.readReg64 .x11 = cursor ∧
      next.readReg64 .x4 = q.readReg64 .x4 ∧ next.readReg64 .x3 = q.readReg64 .x3 := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · change ((q.setMem m).writeReg64 .x11 cursor).readReg64 .x11 = _
      simp [Arm64.Reg.x11]
    · change ((q.setMem m).writeReg64 .x11 cursor).readReg64 .x4 = _
      simp [Arm64.Reg.x11, Arm64.Reg.x4]
    · change ((q.setMem m).writeReg64 .x11 cursor).readReg64 .x3 = _
      simp [Arm64.Reg.x11, Arm64.Reg.x3]
  have frame := projected formed (s.mem.write8 addr byte) (addr + 1#64)
  obtain ⟨memory, live, newCursor, oldLength, oldSource⟩ := frame
  have correctPrefix : byte = (UInt8.ofNat (len+0x80)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have noWrap : len + 0x80 < 2^64 := by omega
    simp [byte, raw, length, BitVec.toNat_add, Nat.mod_eq_of_lt (show len < 2^64 by omega),
      Nat.mod_eq_of_lt noWrap, BitVec.truncate_eq_setWidth, UInt8.toBitVec, UInt8.ofNat]
  have retainLen : formed.readReg64 .x4 = s.readReg64 .x4 := by
    simp [formed, Arm64.Reg.x4, Arm64.Reg.x5]
  have retainSource : formed.readReg64 .x3 = s.readReg64 .x3 := by
    simp [formed, Arm64.Reg.x3, Arm64.Reg.x5]
  have savedCode : (program base).CodeLoaded after.mem := by
    have eq : after.mem = stored.mem := by
      exact memory
    exact eq.symm ▸ kept
  have keep1 : CopyKeepsLoop s formed :=
    (copy_loop_write_kept s 5 _ (by decide)).trans (copy_loop_advance_kept _)
  have keep2 : CopyKeepsLoop formed stored :=
    ((copy_loop_mem_kept _ _).trans (copy_loop_write_kept _ 11 _ (by decide))).trans
      (copy_loop_advance_kept _)
  refine ⟨after, _, head.append tail, rfl, rfl, savedCode, live.trans running, oldLength.trans retainLen,
    oldSource.trans retainSource, newCursor, memory.trans (by rw [correctPrefix]),
    (keep1.trans keep2).trans (copy_loop_pc_kept _ _), ?_⟩
  have deep : stored.sp = s.sp := rfl
  simp only [encodeShortBytesHeaderEvents, pc, atJump, deep, BitVec.add_assoc] <;> rfl

end Rlp.ARM64
