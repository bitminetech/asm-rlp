import RlpProofs.ARM64.EncodeByteRecord
import RlpProofs.ARM64.EncodeListRecord
import RlpProofs.ARM64.EncodeSelect
import RlpProofs.ARM64.EncodeBudget

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open EthLib.Serialization.Rlp

private theorem subWord {m : Crypto.Baseline.Memory} {addr : Addr} {offset value : Nat}
    (word : WordAt m addr (offset+16) value) :
    WordAt m (addr+BitVec.ofNat 64 offset) 16 value := by
  refine ⟨word.1, fun lane => ?_⟩
  have raw := word.2 lane
  simpa only [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_assoc] using raw

private theorem payload_size_le_encoded (bytes : ByteArray) (fits : bytes.size < 2^64) :
    bytes.size ≤ ((encodeBytes bytes).toOption.getD ByteArray.empty).size := by
  by_cases literal : isSingleLowByte bytes = true
  · have exactBytes : encodeBytes bytes = .ok bytes := by simp [encodeBytes, literal]
    rw [exactBytes]
    exact Nat.le_refl _
  · have nonliteral := Bool.eq_false_of_not_eq_true literal
    have emitted {head : ByteArray}
        (header : lengthPrefix .bytes bytes.size = .ok head) :
        bytes.size ≤ ((encodeBytes bytes).toOption.getD ByteArray.empty).size := by
      have encoded : encodeBytes bytes = .ok (head ++ bytes) := by
        simp [encodeBytes, nonliteral, header, bind, Except.bind, pure, Except.pure]
      rw [encoded]
      change bytes.size ≤ (head ++ bytes).size
      rw [ByteArray.size_append]
      omega
    by_cases short : bytes.size < 56
    · exact emitted (encode_short_bytes_prefix_spec short)
    · exact emitted (encode_long_prefix_spec .bytes (by omega) fits)

private theorem transport_commit {base : Addr} {before selected after : Arm64.State} {piece : ByteArray}
    (memory : selected.mem = before.mem)
    (cursor : selected.readReg64 .x11 = before.readReg64 .x11)
    (kept : CopyKeepsLoop before selected)
    (wrote : EncodeCommitted base selected after piece) : EncodeCommitted base before after piece := by
  refine ⟨wrote.pc, wrote.image, wrote.active, ?_, wrote.table.trans (kept 12 (by decide) (by decide)),
    wrote.count.trans (kept 13 (by decide) (by decide)), wrote.data.trans (kept 14 (by decide) (by decide)),
    wrote.scratch.trans (kept 15 (by decide) (by decide)), wrote.index.trans (kept 16 (by decide) (by decide)), ?_, kept.trans wrote.frame⟩
  · rw [wrote.cursor, cursor]
  · simpa only [memory, cursor] using wrote.writes

def encodeRecordBodyEvents (base sp : Addr) (items data scratch : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) (i : Nat) (out : Addr) : List Rlp.Baseline.Event :=
  let row := recordAt records i
  match row.kind with
  | .bytes => encodeByteRecordEvents base sp (items.base+BitVec.ofNat 64 (itemsOffset+32*i))
      (data.base+BitVec.ofNat 64 (dataOffset+row.offset)) out row.length bytes[row.offset]!
  | .list => encodeListRecordEvents base sp (scratch.base+BitVec.ofNat 64 (8+8*i)) out
      ((childrenOf records i).map (subtreeLength records bytes)).sum

def encodeRecordEvents (base sp : Addr) (items data scratch output : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) (i : Nat) : List Rlp.Baseline.Event :=
  let out := output.base+BitVec.ofNat 64 (24+(wireSpan (wirePiece records bytes) 0 i).size)
  (encodeSelectEvents base sp (items.base+BitVec.ofNat 64 (itemsOffset+32*i)) ++
    encodeRecordBodyEvents base sp items data scratch itemsOffset dataOffset records bytes i out) ++
    [measureEvent (base+0x4fc#64) sp, measureEvent (base+0x500#64) sp]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
/-- A forward cursor at a real preorder entry retires all instructions of
that record, updates the canonical byte prefix, and branches back with the
next index. Both actual record kinds are covered, including all byte headers. -/
theorem encode_one_record {P : Addr → Prop} {base ret : Addr} {items data scratch out : Region}
    {itemsOffset dataOffset : Nat} {records : Array Record} {bytes : ByteArray}
    {before s : Arm64.State} {i : Nat}
    (wf : WellFormed records bytes) (within : i < records.size)
    (cursor : EncodeRecordCursor base items data scratch out itemsOffset dataOffset records bytes before s i)
    (code : CodeProtected P base)
    (outValid : out.Valid) (outFits : out.bytes < wordLimit) (scratchValid : scratch.Valid)
    (enoughScratch : scratchSize records.size ≤ scratch.bytes)
    (enoughOut : 24+(wireSpan (wirePiece records bytes) 0 records.size).size ≤ out.bytes)
    (apartItems : out.Disjoint items) (apartData : out.Disjoint data) (apartScratch : out.Disjoint scratch)
    (itemsGrant : ∀ a, items.Contains a → P a) (dataGrant : ∀ a, data.Contains a → P a)
    (scratchGrant : ∀ a, scratch.Contains a → P a) (outGrant : ∀ a, out.Contains a → P a) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ encodeRecordCost records i ∧
      EncodeRecordCursor base items data scratch out itemsOffset dataOffset records bytes before after (i+1) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeRecordEvents base s.sp items data scratch out itemsOffset dataOffset records bytes i := by
  let row := recordAt records i
  let offset := 24 + (wireSpan (wirePiece records bytes) 0 i).size
  let piece := wirePiece records bytes i
  have pieceRoom : offset + piece.size ≤ out.bytes := by
    have unroll := wireSpan_next (wirePiece records bytes) 0 i
    rw [Nat.zero_add] at unroll
    have room := wireSpan_prefix_size (wirePiece records bytes) 0 (i+1) records.size (by omega)
    rw [unroll, ByteArray.size_append] at room
    dsimp [offset,piece]
    omega
  have measureRoom : 24+(wireSpan (wirePiece records bytes) 0 (i+1)).size ≤ out.bytes := by
    rw [wireSpan_next, ByteArray.size_append, Nat.zero_add]
    simpa only [offset, piece, Nat.add_assoc] using pieceRoom
  have rowEq : records[i] = row := by
    simp only [row, recordAt, Array.getElem?_eq_getElem within, Option.getD_some]
  obtain ⟨picked, first, select, firstLen, selectPC, image, live, address, tag, off, same, ptr, kept, selectedEvents⟩ :=
    encode_select_record (ret := ret) within cursor code (fun a h => cursor.readable a (.inl h)) itemsGrant
  have allowWrite (a : Addr) (h : out.Contains a) : picked.mem.canWrite a 1 = true := by
    rw [same]
    exact cursor.writable a h
  have finish {t : Arm64.State} {middle : List Rlp.Baseline.Event}
      (raw : ProtectedPrefix P base ret picked middle t) (cost : middle.length+6 ≤ encodeRecordCost records i)
      (wrote : EncodeCommitted base picked t piece)
      (writes : ∀ a n, t.mem.canWrite a n = picked.mem.canWrite a n)
      (reads : ∀ a n, picked.mem.canRead a n = true → t.mem.canRead a n = true)
      (events : middle = encodeRecordBodyEvents base s.sp items data scratch itemsOffset dataOffset records bytes i
        (out.base+BitVec.ofNat 64 offset)) :
      ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ encodeRecordCost records i ∧
        EncodeRecordCursor base items data scratch out itemsOffset dataOffset records bytes before after (i+1) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeRecordEvents base s.sp items data scratch out itemsOffset dataOffset records bytes i := by
    have finalWrite (a : Addr) (n : Nat) : t.mem.canWrite a n = s.mem.canWrite a n := by rw [writes,same]
    have finalRead (a : Addr) (n : Nat) (h : s.mem.canRead a n = true) : t.mem.canRead a n = true :=
      reads a n (by rwa [same])
    obtain ⟨last, next⟩ := encode_record_commit (ret := ret) cursor within code outValid outFits
      scratchValid enoughScratch apartItems apartData apartScratch measureRoom
      (transport_commit same ptr kept wrote) finalWrite finalRead
    refine ⟨_, _, (select.append raw).append last, ?_, next, finalRead, ?_⟩
    · simp only [List.length_append, firstLen, List.length_cons, List.length_nil]
      omega
    · have stack : t.sp = s.sp := wrote.frame.stack.trans kept.stack
      rw [selectedEvents, events, wrote.pc, stack]
      simp only [encodeRecordEvents, offset, BitVec.add_assoc] <;> rfl
  cases shape : row.kind with
  | list =>
    have isList : (recordAt records i).kind = .list := shape
    have atKind : picked.readReg64 .x2 = 2#64 := by rw [tag,rowEq,shape] <;> rfl
    have number : picked.readReg64 .x16 = BitVec.ofNat 64 i :=
      (kept 16 (by decide) (by decide)).trans cursor.index
    have slot : picked.readReg64 .x15 = scratch.base+8#64 :=
      (kept 15 (by decide) (by decide)).trans cursor.scratchWords
    have suffix : ScratchSuffix picked.mem scratch records bytes 0 := same.symm ▸ cursor.measured
    have slotRead : picked.mem.canRead (scratch.base + BitVec.ofNat 64 (8+8*i)) 8 = true := by
      rw [same]
      exact caller_region_read s.mem scratch scratchValid (fun a h => cursor.readable a (.inr (.inr h))) _ 8
        (by unfold scratchSize at enoughScratch; omega)
    have slotOwned (lane : Nat) (inside : lane < 8) : P (scratch.base + BitVec.ofNat 64 (8+8*i+lane)) :=
      scratchGrant _ (caller_region_contains_offset scratch scratchValid _ (by unfold scratchSize at enoughScratch; omega))
    have dest (k : Nat) (h : k < piece.size) : out.Contains (picked.readReg64 .x11+BitVec.ofNat 64 k) := by
      rw [ptr, cursor.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset out outValid _ (by change k < piece.size at h; dsimp [offset] at pieceRoom; omega)
    obtain ⟨after, middle, raw, cost, wrote, writes, reads, recordsEvents⟩ := encode_list_record (ret := ret)
      within isList atKind number slot suffix selectPC image live code slotRead slotOwned
      (fun k h => allowWrite _ (dest k h)) (fun k h => outGrant _ (dest k h))
    refine finish raw (by unfold encodeRecordCost recordCopyBytes; rw [isList]; omega) wrote writes reads ?_
    rw [recordsEvents, kept.stack, ptr, cursor.cursor]
    simp only [encodeRecordBodyEvents, isList, offset]
  | bytes =>
    have isBytes : (recordAt records i).kind = .bytes := shape
    have inData := (wf.record i within).2.2
    rw [isBytes] at inData
    have dataFits : row.offset+row.length ≤ bytes.size := inData.2
    have entryRow := cursor.sourceTable.2 ⟨i,within⟩
    have width : row.length < wordLimit := by
      have w := entryRow.2.2.1.1
      simpa only [rowEq] using w
    have atKind : picked.readReg64 .x2 = 1#64 := by rw [tag,rowEq,shape] <;> rfl
    have offs : picked.readReg64 .x3 = BitVec.ofNat 64 row.offset := by rw [off,rowEq]
    have readySource : picked.readReg64 .x14 = data.base + BitVec.ofNat 64 dataOffset :=
      (kept 14 (by decide) (by decide)).trans cursor.payload
    have outputCursor : picked.readReg64 .x11 = out.base + BitVec.ofNat 64 offset := ptr.trans cursor.cursor
    have word : WordAt (machineMemory picked) (items.base+BitVec.ofNat 64 (itemsOffset+32*i)) 16 row.length := by
      have exactWord := entryRow.2.2.1
      change WordAt (machineMemory s) items.base (itemsOffset+32*i+16) records[i].length at exactWord
      rw [rowEq] at exactWord
      rw [show machineMemory picked = machineMemory s from congrArg Arm64.Memory.read8 same]
      exact subWord exactWord
    have itemRoom := cursor.sourceTable.1.2.2.2.1
    have readRow : picked.mem.canRead ((items.base+BitVec.ofNat 64 (itemsOffset+32*i))+16#64) 8 = true := by
      have valid : (Region.mk (items.base+BitVec.ofNat 64 itemsOffset) (32*records.size)).Valid :=
        (subregion cursor.sourceTable.1.1.1 itemRoom (by omega)).1
      rw [same]
      have read := caller_region_read s.mem _ valid (fun a h => cursor.readable a (.inl h))
        (32*i+16) 8 (by change 32*i+16+8 ≤ 32*records.size; omega)
      simpa only [Region.base, BitVec.ofNat_add, BitVec.add_assoc] using read
    have headerOwn (j : Nat) (bound : j < 8) :
        P (items.base+BitVec.ofNat 64 (itemsOffset+32*i)+16#64+BitVec.ofNat 64 j) := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact itemsGrant _ (caller_region_contains_offset items cursor.sourceTable.1.1.1 _ (by omega))
    have actualSize : (bytes.extract row.offset (row.offset+row.length)).size = row.length := by
      rw [ByteArray.size_extract,Nat.min_eq_left dataFits]
      omega
    have pieceEq : piece = (encodeBytes (bytes.extract row.offset (row.offset+row.length))).toOption.getD ByteArray.empty := by
      simp [piece,wirePiece,isBytes,row]
    have rawRoom : offset+row.length ≤ out.bytes := by
      have lower := payload_size_le_encoded (bytes.extract row.offset (row.offset+row.length)) (by rwa [actualSize])
      rw [actualSize, ← pieceEq] at lower
      omega
    have borrowed : ByteListAt (machineMemory picked) data dataOffset bytes := by
      rw [show machineMemory picked = machineMemory s from congrArg Arm64.Memory.read8 same]
      exact cursor.sourcePayload
    obtain ⟨after, body, raw, cost, wrote, writes, reads, recordsEvents⟩ := encode_byte_record (ret := ret)
      row atKind address offs readySource outputCursor word readRow headerOwn borrowed dataFits outValid outFits apartData
      rawRoom (by rwa [← pieceEq]) selectPC image live code
      (fun a h => by rw [same]; exact cursor.readable a (.inr (.inl h))) allowWrite dataGrant outGrant
    rw [← pieceEq] at wrote
    exact finish raw (by unfold encodeRecordCost recordCopyBytes; rw [isBytes]; simp only [if_true]; dsimp [row] at cost; omega)
      wrote writes reads (by
        rw [recordsEvents, kept.stack, outputCursor]
        simp only [encodeRecordBodyEvents, isBytes, row])

end Rlp.ARM64
