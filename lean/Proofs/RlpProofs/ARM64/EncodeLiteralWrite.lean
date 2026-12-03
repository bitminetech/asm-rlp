import RlpProofs.ARM64.EncodeLiteral
import RlpProofs.ARM64.EncodeCopyState
import RlpProofs.ARM64.EncodePrefixBytes
import Proofs.ARM64.ImportedMemory

namespace Rlp.ARM64
open Crypto.ARM64.Imported Rlp.Layout

/-- A classified singleton literal writes its loaded octet directly
and jumps to the exact next-record increment. -/
theorem encode_literal_write {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x42c#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true) (owned : P (s.readReg64 .x11)) :
    let dst := s.readReg64 .x11
    let byte := (s.readReg64 .x5).truncate 8
    let stored := ((s.setMem (s.mem.write8 dst byte)).writeReg64 .x11 (dst + 1#64)).advancePC
    let after := stored.setPC (base + 0x4fc#64)
    ProtectedPrefix P base ret s
      [encodeByteEvent s.pc s.sp dst, measureEvent (s.pc + 4#64) s.sp] after ∧
      (program base).CodeLoaded after.mem ∧ after.status = .Running ∧
      after.mem.read8 dst = byte ∧ after.readReg64 .x11 = dst + 1#64 ∧
      (∀ addr, addr ≠ dst → after.mem.read8 addr = s.mem.read8 addr) ∧
      after.mem = s.mem.write8 dst byte ∧ CopyKeepsLoop s after := by
  let dst := s.readReg64 .x11
  let value := (s.readReg64 .x5).truncate 8
  let stored := ((s.setMem (s.mem.write8 dst value)).writeReg64 .x11 (dst + 1#64)).advancePC
  obtain ⟨head, kept, wrote⟩ := encode_emit_byte (off := 0x42c) (ret := ret) 5
    (by rw [imageBytes_eq]; decide) (by decide +kernel) pc mapped running code writable owned
  have atBranch : stored.pc = base + 0x430#64 := by
    simp [stored, Arm64.State.setMem, pc, BitVec.add_assoc]
  have tail := unconditional_branch (s := stored) (ret := ret) 0xcc#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) atBranch kept (by exact running) code
  have here : stored.pc + 0xcc#64 = base + 0x4fc#64 := by
    rw [atBranch, BitVec.add_assoc]
    rfl
  rw [here] at tail
  have cursor : stored.readReg64 .x11 = dst + 1#64 := by
    change ((s.setMem (s.mem.write8 dst value)).writeReg64 .x11 (dst + 1#64)).readReg64 .x11 = _
    simp [Arm64.Reg.x11]
  let after := stored.setPC (base + 0x4fc#64)
  have fields (q : Arm64.State) (next : Addr) :
      (q.setPC next).mem = q.mem ∧ (q.setPC next).status = q.status ∧
        (q.setPC next).readReg64 .x11 = q.readReg64 .x11 := ⟨rfl, rfl, rfl⟩
  have finalFields : after.mem = stored.mem ∧ after.status = stored.status ∧
      after.readReg64 .x11 = stored.readReg64 .x11 := fields stored _
  have loadedAfter : (program base).CodeLoaded after.mem := finalFields.1.symm ▸ kept
  have savedByte : after.mem.read8 dst = value := by
    rw [finalFields.1]
    exact wrote
  refine ⟨head.append tail, loadedAfter, finalFields.2.1.trans (by exact running), savedByte,
    finalFields.2.2.trans cursor, ?_, ?_, ?_⟩
  · intro addr outside
    change (s.mem.write8 dst value).read8 addr = _
    rw [read8_write8, if_neg outside]
  · exact finalFields.1
  · have keepsStore : CopyKeepsLoop s stored :=
      ((copy_loop_mem_kept s _).trans (copy_loop_write_kept _ 11 _ (by decide))).trans
        (copy_loop_advance_kept _)
    exact keepsStore.trans (copy_loop_pc_kept _ _)

end Rlp.ARM64
