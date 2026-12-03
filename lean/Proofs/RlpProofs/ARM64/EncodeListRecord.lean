import RlpProofs.ARM64.EncodeListEmit
import RlpProofs.ARM64.EncodeListLoad
import RlpProofs.ARM64.EncodeRecordCommit

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open EthLib.Serialization.Rlp

def encodeListRecordEvents (base sp slot out : Addr) (payload : Nat) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x408#64) sp, measureEvent (base+0x40c#64) sp,
    measureEvent (base+0x4a0#64) sp (measureByteRange slot 8)] ++
      encodeListEmitEvents base sp out payload

set_option maxRecDepth 16384 in
/-- From the type branch of an actual list row, load its measured slot and
commit exactly that list's wire piece before the common record increment. -/
theorem encode_list_record {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {scratch : Region} {records : Array Record} {bytes : ByteArray} {i : Nat}
    (inside : i < records.size) (list : (recordAt records i).kind = .list)
    (kindReg : s.readReg64 .x2 = 2#64) (index : s.readReg64 .x16 = BitVec.ofNat 64 i)
    (slot : s.readReg64 .x15 = scratch.base + 8#64)
    (measured : ScratchSuffix s.mem scratch records bytes 0)
    (pc : s.pc = base + 0x408#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (slotRead : s.mem.canRead (scratch.base + BitVec.ofNat 64 (8+8*i)) 8 = true)
    (slotGrant : ∀ k, k < 8 → P (scratch.base + BitVec.ofNat 64 (8+8*i+k)))
    (writable : ∀ k, k < (wirePiece records bytes i).size →
      s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 k) 1 = true)
    (owns : ∀ k, k < (wirePiece records bytes i).size →
      P (s.readReg64 .x11 + BitVec.ofNat 64 k)) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 113 ∧
      EncodeCommitted base s after (wirePiece records bytes i) ∧
      (∀ a n, after.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeListRecordEvents base s.sp (scratch.base+BitVec.ofNat 64 (8+8*i))
        (s.readReg64 .x11) ((childrenOf records i).map (subtreeLength records bytes)).sum := by
  let payload := ((childrenOf records i).map (subtreeLength records bytes)).sum
  let total := subtreeLength records bytes i
  let decoded := comparedState s 2 (.imm 1)
  let branch := decoded.setPC (base + 0x4a0#64)
  have chosen := EncodeDispatch.kind.retire (ret := ret) pc mapped running code
  have first : ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc+4#64) s.sp] branch := by
    simpa [branch, decoded, EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold,
      EncodeDispatch.displacement, UnsignedTest.test, Arm64.Reg.x2, kindReg, pc, BitVec.add_assoc] using chosen
  have slotWord := measured i (Nat.zero_le _) inside
  have loadedSize : total = prefixSize payload + payload := by
    simpa only [total, payload, subtreeLength_eq records bytes i inside, recordLength, list]
  have inLimit : total < wordLimit := slotWord.1
  have fit : prefixSize payload + payload < wordLimit := loadedSize ▸ inLimit
  have actualAddr : branch.readReg64 .x15 + (branch.readReg64 .x16 <<< (3 : Nat)) =
      scratch.base + BitVec.ofNat 64 (8+8*i) := by
    have a : branch.readReg64 .x15 = scratch.base + 8#64 := slot
    have b : branch.readReg64 .x16 = BitVec.ofNat 64 i := index
    have times8 : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8*i) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [a,b,times8,BitVec.ofNat_add,BitVec.add_assoc]
  have aWord : branch.mem.read64 (branch.readReg64 .x15 + (branch.readReg64 .x16 <<< (3 : Nat))) =
      BitVec.ofNat 64 total := by
    rw [actualAddr]
    exact read_word_at slotWord
  have load := encode_list_load (s := branch) (ret := ret) rfl mapped running code (BitVec.ofNat 64 total)
    aWord (by rw [actualAddr]; exact slotRead)
    (by intro k h; rw [actualAddr, BitVec.add_assoc, ← BitVec.ofNat_add]; exact slotGrant k h)
  let ready := (branch.writeReg64 .x4 (BitVec.ofNat 64 total)).advancePC
  have readPC : ready.pc = base + 0x4a4#64 := by
    simp [ready, branch, Arm64.State.setPC, BitVec.add_assoc]
  have input : ready.readReg64 .x4 = BitVec.ofNat 64 (prefixSize payload + payload) := by
    simp [ready, Arm64.Reg.x4, loadedSize]
  have stated (q : Arm64.State) (flags : Arm64.PState) (target : Addr) (bits : Addr) :
      let next := (((q.setPState flags).setPC target).writeReg64 .x4 bits).advancePC
      next.readReg64 .x11 = q.readReg64 .x11 := by
    change (((q.setPState flags).setPC target).writeReg64 .x4 bits).readReg64 .x11 = _
    simp [Arm64.Reg.x4, Arm64.Reg.x11]
  have cursor : ready.readReg64 .x11 = s.readReg64 .x11 := stated s _ _ _
  have piece : wirePiece records bytes i = (lengthPrefix .list payload).toOption.getD ByteArray.empty := by
    simp [wirePiece, list, payload]
  have size : (wirePiece records bytes i).size = prefixSize payload := by
    rw [piece]
    by_cases short : payload < 56
    · rw [encode_short_list_prefix_spec short, prefixSize, if_pos short]
      rfl
    · have wide := Nat.le_of_not_gt short
      have fitPayload : payload < 2^64 := by unfold wordLimit at fit; omega
      rw [encode_long_prefix_spec .list wide fitPayload, prefix_long wide]
      change (⟨#[UInt8.ofNat (PayloadKind.list.offset+55+EthLib.Base.ByteOrder.byteLength payload)]⟩ ++
        bigEndian payload : ByteArray).size = _
      rw [ByteArray.size_append]
      simp [bigEndian, ByteArray.size]
  obtain ⟨after, rest, emit, n, done, live, mappedAfter, delta, up, keep, permits, readPerms, observations⟩ :=
    encode_list_emit (s := ready) (ret := ret) fit input readPC mapped running code
      (fun k h => by rw [cursor]; exact writable k (by rwa [size]))
      (fun k h => by rw [cursor]; exact owns k (by rwa [size]))
  have keptReady : CopyKeepsLoop s ready := by
    have compare : CopyKeepsLoop s branch :=
      (copy_loop_flags_kept s _).trans (copy_loop_pc_kept _ _)
    have readWord : CopyKeepsLoop branch ready :=
      (copy_loop_write_kept branch 4 _ (by decide)).trans (copy_loop_advance_kept _)
    exact compare.trans readWord
  have kept : CopyKeepsLoop s after := keptReady.trans keep
  refine ⟨after, _, (first.append load).append emit, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
    ⟨done, mappedAfter, live, ?_, kept 12 (by decide) (by decide), kept 13 (by decide) (by decide),
      kept 14 (by decide) (by decide), kept 15 (by decide) (by decide), kept 16 (by decide) (by decide), ?_, kept⟩,
    ?_, ?_, ?_⟩
  · simpa only [cursor, size] using up
  · rw [piece]
    simpa only [cursor] using delta
  · exact permits
  · exact readPerms
  · have branchSP : branch.sp = s.sp := rfl
    have branchPC : branch.pc = base+0x4a0#64 := rfl
    rw [observations, keptReady.stack, cursor, actualAddr, branchSP, branchPC, pc]
    simp only [encodeListRecordEvents, payload, BitVec.add_assoc, List.cons_append, List.nil_append] <;> rfl

end Rlp.ARM64
