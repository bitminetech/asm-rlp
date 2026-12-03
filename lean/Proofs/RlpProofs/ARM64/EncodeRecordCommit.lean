import RlpProofs.ARM64.EncodeTraversal
import RlpProofs.ARM64.EncodeRecordNext
import RlpProofs.ARM64.EncodeByteDelta
import RlpProofs.LayoutTransport

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

/-- A native record emitter reaches the common increment after committing
only its declared wire piece. These are the live loop registers needed by
the next record. -/
structure EncodeCommitted (base : Addr) (s t : Arm64.State) (piece : ByteArray) : Prop where
  pc : t.pc = base + 0x4fc#64
  image : (program base).CodeLoaded t.mem
  active : t.status = .Running
  cursor : t.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 piece.size
  table : t.readReg64 .x12 = s.readReg64 .x12
  count : t.readReg64 .x13 = s.readReg64 .x13
  data : t.readReg64 .x14 = s.readReg64 .x14
  scratch : t.readReg64 .x15 = s.readReg64 .x15
  index : t.readReg64 .x16 = s.readReg64 .x16
  writes : ByteDelta s.mem t.mem (s.readReg64 .x11) piece
  frame : CopyKeepsLoop s t

set_option maxRecDepth 16384 in
/-- A complete native record slice preserves the three borrowed inputs and
advances the output invariant at the fetched increment and back edge. -/
theorem encode_record_commit {P : Addr → Prop} {base ret : Addr} {items data scratch output : Region}
    {itemsOffset dataOffset : Nat} {records : Array Record} {bytes : ByteArray}
    {before s t : Arm64.State} {i : Nat}
    (head : EncodeRecordCursor base items data scratch output itemsOffset dataOffset records bytes before s i)
    (inside : i < records.size) (code : CodeProtected P base)
    (outputValid : output.Valid) (outputFits : output.bytes < wordLimit) (scratchValid : scratch.Valid)
    (scratchCapacity : scratchSize records.size ≤ scratch.bytes)
    (itemsApart : output.Disjoint items) (dataApart : output.Disjoint data)
    (scratchApart : output.Disjoint scratch)
    (room : 24 + (wireSpan (wirePiece records bytes) 0 (i+1)).size ≤ output.bytes)
    (recordBytes : EncodeCommitted base s t (wirePiece records bytes i))
    (writePerms : ∀ a n, t.mem.canWrite a n = s.mem.canWrite a n)
    (readPerms : ∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true) :
    let final := (t.writeReg64 .x16 (t.readReg64 .x16 + 1#64)).setPC (base + 0x3f8#64)
    ProtectedPrefix P base ret t [measureEvent t.pc t.sp, measureEvent (t.pc + 4#64) t.sp] final ∧
      EncodeRecordCursor base items data scratch output itemsOffset dataOffset records bytes before final (i+1) := by
  let final := (t.writeReg64 .x16 (t.readReg64 .x16 + 1#64)).setPC (base + 0x3f8#64)
  let old := wireSpan (wirePiece records bytes) 0 i
  let piece := wirePiece records bytes i
  have path := encode_record_next (ret := ret) recordBytes.pc recordBytes.image recordBytes.active code
  have concatenate : wireSpan (wirePiece records bytes) 0 (i+1) = old ++ piece := by
    simpa only [Nat.zero_add] using wireSpan_next (wirePiece records bytes) 0 i
  have extent : 24 + old.size + piece.size ≤ output.bytes := by
    rw [concatenate, ByteArray.size_append] at room
    omega
  have fits : 24 + (wireSpan (wirePiece records bytes) 0 (i+1)).size < 2^64 := by
    exact Nat.lt_of_le_of_lt room outputFits
  have loc (lane : Nat) : s.readReg64 .x11 + BitVec.ofNat 64 lane =
      output.base + BitVec.ofNat 64 (24 + old.size + lane) := by
    rw [head.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
  have kept {r : Region} (apart : output.Disjoint r) : RegionAgrees r (machineMemory s) (machineMemory final) := by
    intro addr owns
    change s.mem.read8 addr = t.mem.read8 addr
    apply Eq.symm
    apply recordBytes.writes.frame
    intro lane within equal
    apply apart addr
    refine ⟨?_, owns⟩
    rw [equal, loc]
    change lane < piece.size at within
    exact caller_region_contains_offset output outputValid _ (by omega)
  have payload : BytesAt (machineMemory final) output.base (24+old.size) piece := by
    intro lane
    have wrote := recordBytes.writes.bytes lane
    change t.mem.read8 (s.readReg64 .x11 + BitVec.ofNat 64 (0+lane.val)) = _ at wrote
    rw [Nat.zero_add, loc] at wrote
    exact wrote
  have readScratch : ScratchSuffix final.mem scratch records bytes 0 := by
    intro j fromStart inTable
    have word := head.measured j fromStart inTable
    refine ⟨word.1, fun lane => ?_⟩
    have within : 8+8*j+lane.val < scratch.bytes := by
      unfold scratchSize at scratchCapacity
      have := lane.isLt
      omega
    exact ((kept scratchApart) _ (caller_region_contains_offset scratch scratchValid _ within)).symm.trans (word.2 lane)
  have advancedIndex : final.readReg64 .x16 = BitVec.ofNat 64 (i+1) := by
    change (t.writeReg64 .x16 (t.readReg64 .x16 + 1#64)).readReg64 .x16 = _
    have written : (t.writeReg64 .x16 (t.readReg64 .x16 + 1#64)).readReg64 .x16 =
        t.readReg64 .x16 + 1#64 := by simp [Arm64.Reg.x16]
    rw [written, recordBytes.index, head.index, BitVec.ofNat_add]
  have advanceCursor :
      final.readReg64 .x11 = output.base + BitVec.ofNat 64
        (24 + (wireSpan (wirePiece records bytes) 0 (i+1)).size) := by
    have same : final.readReg64 .x11 = t.readReg64 .x11 := by
      change (t.writeReg64 .x16 (t.readReg64 .x16 + 1#64)).readReg64 .x11 = _
      simp [Arm64.Reg.x16, Arm64.Reg.x11]
    rw [same, recordBytes.cursor, concatenate, ByteArray.size_append]
    simpa only [Nat.add_assoc] using loc piece.size
  have unchangedRegister (r : BitVec 5) (neq : r ≠ 16#5) :
      final.readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
    change (t.writeReg64 .x16 (t.readReg64 .x16 + 1#64)).readReg64 (.gpr r) = _
    by_cases zero : r = 31#5
    · subst r
      rfl
    · simp [Arm64.Reg.x16, neq, zero]
  refine ⟨path, ⟨rfl, advancedIndex, ?_, ?_, ?_, ?_, advanceCursor,
    head.sourceTable.transport (kept itemsApart), head.sourcePayload.transport (kept dataApart),
    readScratch, ?_, recordBytes.image, recordBytes.active, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (unchangedRegister 13 (by decide)).trans (recordBytes.count.trans head.count)
  · exact (unchangedRegister 12 (by decide)).trans (recordBytes.table.trans head.table)
  · exact (unchangedRegister 14 (by decide)).trans (recordBytes.data.trans head.payload)
  · exact (unchangedRegister 15 (by decide)).trans (recordBytes.scratch.trans head.scratchWords)
  · refine Rlp.Layout.EncodedPrefix.append head.outputBytes inside fits payload ?_
    intro a no
    change t.mem.read8 a = s.mem.read8 a
    refine recordBytes.writes.frame a ?_
    intro k h
    rw [loc]
    exact no k h
  · intro a inside
    exact readPerms a 1 (head.readable a inside)
  · intro a inside
    change t.mem.canWrite a 1 = true
    rw [writePerms]
    exact head.writable a inside
  · exact recordBytes.frame.stack.trans head.stack
  · exact recordBytes.frame.vectors.trans head.vectors
  · have onlyPC : nonvolatile final = nonvolatile (t.writeReg64 .x16 (t.readReg64 .x16 + 1#64)) := by
      funext j
      rfl
    exact onlyPC.trans ((nv_write_gpr t 16 _ (by decide)).trans (recordBytes.frame.nonvolatile.trans head.preserved))

end Rlp.ARM64
