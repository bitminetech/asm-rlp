import RlpProofs.Region
import RlpProofs.ARM64.EncodeBytesRecord
import RlpProofs.ARM64.EncodeRecordPayload

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open EthLib.Serialization.Rlp

def encodeByteRecordEvents (base sp descriptor source out : Addr) (n : Nat) (byte : UInt8) :
    List Rlp.Baseline.Event :=
  [measureEvent (base+0x408#64) sp, measureEvent (base+0x40c#64) sp,
    measureEvent (base+0x410#64) sp (measureByteRange (descriptor+16#64) 8),
    measureEvent (base+0x414#64) sp] ++ encodeBytesAtSelectionEvents base sp source out n byte

set_option maxRecDepth 16384 in
/-- The byte-string record route reads the selected descriptor's actual
length word and forms its payload pointer before retiring the entire emitter. -/
theorem encode_byte_record {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {data out : Region} {bytes : ByteArray} {dataOffset destOffset : Nat}
    (row : Record) {recordAddr : Addr}
    (kindReg : s.readReg64 .x2 = 1#64) (rowPtr : s.readReg64 .x17 = recordAddr)
    (offReg : s.readReg64 .x3 = BitVec.ofNat 64 row.offset)
    (srcPtr : s.readReg64 .x14 = data.base + BitVec.ofNat 64 dataOffset)
    (outPtr : s.readReg64 .x11 = out.base + BitVec.ofNat 64 destOffset)
    (word : WordAt (machineMemory s) recordAddr 16 row.length)
    (readRow : s.mem.canRead (recordAddr+16#64) 8 = true)
    (grantRow : ∀ lane, lane < 8 → P (recordAddr+16#64+BitVec.ofNat 64 lane))
    (layout : ByteListAt (machineMemory s) data dataOffset bytes)
    (fits : row.offset+row.length ≤ bytes.size) (validOut : out.Valid) (outFits : out.bytes < wordLimit)
    (disjoint : out.Disjoint data)
    (rawRoom : destOffset+row.length ≤ out.bytes)
    (pieceRoom : destOffset +
      ((encodeBytes (bytes.extract row.offset (row.offset+row.length))).toOption.getD ByteArray.empty).size ≤ out.bytes)
    (pc : s.pc = base + 0x408#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (readSource : ∀ a, (Region.mk (data.base+BitVec.ofNat 64 dataOffset) bytes.size).Contains a →
      s.mem.canRead a 1 = true)
    (writeOut : ∀ a, out.Contains a → s.mem.canWrite a 1 = true)
    (grantData : ∀ a, data.Contains a → P a) (grantOut : ∀ a, out.Contains a → P a) :
    let piece := (encodeBytes (bytes.extract row.offset (row.offset+row.length))).toOption.getD ByteArray.empty
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 5*row.length+53 ∧
      EncodeCommitted base s after piece ∧
      (∀ a n, after.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeByteRecordEvents base s.sp recordAddr
        (data.base+BitVec.ofNat 64 (dataOffset+row.offset)) (s.readReg64 .x11) row.length bytes[row.offset]! := by
  let checked := (comparedState s 2 (.imm 1)).setPC (base + 0x410#64)
  have actual := EncodeDispatch.kind.retire (ret := ret) pc loaded running code
  have head : ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc+4#64) s.sp] checked := by
    simpa [checked, EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold, EncodeDispatch.displacement,
      UnsignedTest.test, Arm64.Reg.x2, kindReg, pc, BitVec.add_assoc] using actual
  have readPtr : checked.readReg64 .x17 = recordAddr := rowPtr
  have lengthWord : checked.mem.read64 (checked.readReg64 .x17+16#64) = BitVec.ofNat 64 row.length := by
    rw [readPtr]
    exact read_word_at word
  have descriptor := encode_bytes_payload (s := checked) (ret := ret) rfl loaded running code
    (BitVec.ofNat 64 row.length) lengthWord (by rw [readPtr]; exact readRow)
    (fun lane h => by rw [readPtr]; exact grantRow lane h)
  let lengthRead := (checked.writeReg64 .x4 (BitVec.ofNat 64 row.length)).advancePC
  let ready := (lengthRead.writeReg64 .x3 (checked.readReg64 .x14 + checked.readReg64 .x3)).advancePC
  have atBytes : ready.pc = base + 0x418#64 := by
    simp [ready, lengthRead, checked, Arm64.State.setPC, BitVec.add_assoc]
  have root : checked.readReg64 .x14 = data.base + BitVec.ofNat 64 dataOffset := srcPtr
  have off : checked.readReg64 .x3 = BitVec.ofNat 64 row.offset := offReg
  have payloadAddr : ready.readReg64 .x3 = data.base + BitVec.ofNat 64 (dataOffset+row.offset) := by
    simp [ready, Arm64.Reg.x3, root, off, BitVec.ofNat_add, BitVec.add_assoc]
  have payloadLen : ready.readReg64 .x4 = BitVec.ofNat 64 row.length := by
    simp [ready, lengthRead, Arm64.Reg.x4, Arm64.Reg.x3]
  have originalCursor : checked.readReg64 .x11 = s.readReg64 .x11 := rfl
  have destination : ready.readReg64 .x11 = s.readReg64 .x11 := by
    simpa [ready, lengthRead, Arm64.Reg.x11, Arm64.Reg.x4, Arm64.Reg.x3] using originalCursor
  have sourceRoom : dataOffset+row.offset+row.length ≤ data.bytes := by
    have room := layout.1.2.2.2.1
    omega
  have loan : CopyLoan P data out (dataOffset+row.offset) destOffset row.length ready := by
    refine ⟨layout.1.1.1, validOut, disjoint, sourceRoom, rawRoom, word.1, payloadAddr, destination.trans outPtr,
      payloadLen, ?_, writeOut, grantData, grantOut⟩
    intro lane h
    have dataExtent : dataOffset+bytes.size ≤ data.bytes := by
      simpa only [Nat.one_mul] using layout.1.2.2.2.1
    have dataRegion : (Region.mk (data.base+BitVec.ofNat 64 dataOffset) bytes.size).Valid :=
      (subregion layout.1.1.1 dataExtent (by omega)).1
    have inside := caller_region_contains_offset _ dataRegion (row.offset+lane)
      (by change row.offset+lane < bytes.size; omega)
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using readSource _ inside
  obtain ⟨after, body, emit, count, record, writes, reads, bodyEvents⟩ :=
    encode_byte_record_body (ret := ret) loan layout fits outFits pieceRoom atBytes loaded running code
  have kept0 : CopyKeepsLoop s checked :=
    (copy_loop_flags_kept s _).trans (copy_loop_pc_kept _ _)
  have kept1 : CopyKeepsLoop checked lengthRead :=
    (copy_loop_write_kept checked 4 _ (by decide)).trans (copy_loop_advance_kept _)
  have kept2 : CopyKeepsLoop lengthRead ready :=
    (copy_loop_write_kept lengthRead 3 _ (by decide)).trans (copy_loop_advance_kept _)
  have kept := (kept0.trans kept1).trans kept2
  refine ⟨after, _, (head.append descriptor).append emit, ?_,
    ⟨record.pc,record.image,record.active,?_,?_,?_,?_,?_,?_,?_,kept.trans record.frame⟩, writes, reads, ?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · simpa only [destination] using record.cursor
  · exact record.table.trans (kept 12 (by decide) (by decide))
  · exact record.count.trans (kept 13 (by decide) (by decide))
  · exact record.data.trans (kept 14 (by decide) (by decide))
  · exact record.scratch.trans (kept 15 (by decide) (by decide))
  · exact record.index.trans (kept 16 (by decide) (by decide))
  · simpa only [destination] using record.writes
  · have startPC : checked.pc = base+0x410#64 := rfl
    rw [bodyEvents, kept.stack, payloadAddr, destination, encodeByteRecordEvents]
    simp only [pc, startPC, kept0.stack, readPtr, List.cons_append, List.nil_append, BitVec.add_assoc] <;> rfl

end Rlp.ARM64
