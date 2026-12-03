import RlpProofs.ARM64.EncodeShortBytes
import RlpProofs.ARM64.EncodeCopyPayload
import RlpProofs.LayoutTransport
import Proofs.ARM64.ImportedZeroPad

namespace Rlp.ARM64
open Rlp.Layout Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open EthLib.Serialization.Rlp

def encodeShortBytesEvents (base sp source out : Addr) (n : Nat) : List Rlp.Baseline.Event :=
  encodeShortBytesHeaderEvents base sp out ++ encodeCopyEvents base sp source (out+1#64) n

set_option maxRecDepth 16384 in
/-- The prefixed short-byte route writes its one-byte header then copies
the full bounded payload through the observed word and byte loops. -/
theorem encode_short_payload {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {src dst : Region} {bytes : ByteArray} {dataOffset itemOffset destOffset n : Nat}
    (loan : CopyLoan P src dst (dataOffset+itemOffset) destOffset n s)
    (layout : ByteListAt (machineMemory s) src dataOffset bytes)
    (fits : itemOffset+n ≤ bytes.size) (outputRoom : destOffset+1+n ≤ dst.bytes) (short : n < 56)
    (notLiteral : isSingleLowByte (bytes.extract itemOffset (itemOffset+n)) = false)
    (pc : s.pc = base + 0x43c#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    let expected := (encodeBytes (bytes.extract itemOffset (itemOffset+n))).toOption.getD ByteArray.empty
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 5*n+6 ∧
      after.pc = base + 0x4fc#64 ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧ after.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (1+n) ∧
      ByteDelta s.mem after.mem (s.readReg64 .x11) expected ∧ CopyKeepsLoop s after ∧
      (∀ addr n, after.mem.canWrite addr n = s.mem.canWrite addr n) ∧
      (∀ addr n, s.mem.canRead addr n = true → after.mem.canRead addr n = true) ∧
      trace = encodeShortBytesEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n := by
  let addr := s.readReg64 .x11
  let header := UInt8.ofNat (n+0x80)
  have dest : dst.Contains addr := by
    change dst.Contains (s.readReg64 .x11)
    rw [loan.destArg]
    exact caller_region_contains_offset dst loan.validDestination _ (by omega)
  obtain ⟨started, first, head, count, atCopy, startCode, active, keepLen, keepSource, cursor, byteWrite, startKeeps, headerEvents⟩ :=
    encode_short_bytes_enter_copy (ret := ret) short loan.counter pc mapped running code
      (loan.writable _ dest) (loan.destLoan _ dest)
  have follow : CopyLoan P src dst (dataOffset+itemOffset) (destOffset+1) n started := by
    refine ⟨loan.validSource, loan.validDestination, loan.separate, loan.sourceRoom, outputRoom,
      loan.countFits, keepSource.trans loan.sourceArg, ?_, keepLen.trans loan.counter, ?_, ?_,
      loan.sourceLoan, loan.destLoan⟩
    · rw [cursor, loan.destArg, BitVec.ofNat_add, BitVec.add_assoc]
    · intro a inside
      rw [byteWrite]
      exact canRead_write8 _ _ _ _ _ (loan.readable a inside)
    · intro a inside
      rw [byteWrite, canWrite_write8]
      exact loan.writable a inside
  have unchanged : RegionAgrees src (machineMemory s) (machineMemory started) := by
    intro addr' inside
    change s.mem.read8 addr' = started.mem.read8 addr'
    rw [byteWrite, read8_write8, if_neg]
    intro eq
    apply loan.separate addr
    refine ⟨dest, ?_⟩
    change src.Contains (s.readReg64 .x11)
    rw [← eq]
    exact inside
  obtain ⟨after, rest, copy, copied, done, live, loaded, finalCursor, copyKeeps, body, canWrite, canRead, copyEvents⟩ :=
    encode_copy_payload (ret := ret) follow (layout.transport unchanged) fits atCopy startCode active code
  have firstByte : ByteDelta s.mem started.mem addr ⟨#[header]⟩ := by
    rw [byteWrite]
    exact ByteDelta.byte _ _ _
  have copiedBytes : ByteDelta started.mem after.mem (addr+1#64)
      (bytes.extract itemOffset (itemOffset+n)) := by simpa only [cursor] using body
  have size : (bytes.extract itemOffset (itemOffset+n)).size = n := by
    rw [ByteArray.size_extract, Nat.min_eq_left fits]
    omega
  have written := firstByte.append copiedBytes (by rw [size]; change 1+n < 2^64; omega)
  refine ⟨after, _, head.append copy, ?_, done, live, loaded, ?_, ?_, startKeeps.trans copyKeeps, ?_, ?_, ?_⟩
  · simp only [List.length_append, count]
    omega
  · rw [finalCursor, cursor, BitVec.ofNat_add, BitVec.add_assoc]
  · have wire : encodeBytes (bytes.extract itemOffset (itemOffset+n)) =
        .ok (⟨#[header]⟩ ++ bytes.extract itemOffset (itemOffset+n)) := by
      simp [encodeBytes, notLiteral, size, encode_short_bytes_prefix_spec short, header,
        bind, Except.bind, pure, Except.pure]
    rw [wire]
    exact written
  · intro a n
    rw [canWrite, byteWrite, canWrite_write8]
  · intro a n read
    apply canRead
    rw [byteWrite]
    exact canRead_write8 _ _ _ _ _ read
  · rw [headerEvents, copyEvents, startKeeps.stack, keepSource, cursor]
    rfl

end Rlp.ARM64
