import RlpProofs.ARM64.EncodeByteWidth
import RlpProofs.ARM64.EncodeLongPrefix
import RlpProofs.ARM64.EncodeCopyPayload
import RlpProofs.LayoutTransport

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

def encodeLongBytesEvents (base sp source out : Addr) (n : Nat) : List Rlp.Baseline.Event :=
  encodeByteWidthEvents base sp (BitVec.ofNat 64 n) ++
    EncodeLengthSite.bytes.longPrefixEvents base sp out n ++
    encodeCopyEvents base sp source (out+BitVec.ofNat 64 (1+byteLength n)) n

set_option maxRecDepth 16384 in
/-- A long byte-string record emits the canonical complete header and
copies its full payload through the actual two native copy phases. -/
theorem encode_long_payload {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {src dst : Region} {bytes : ByteArray} {dataOffset itemOffset destOffset n : Nat}
    (loan : CopyLoan P src dst (dataOffset+itemOffset) destOffset n s)
    (layout : ByteListAt (machineMemory s) src dataOffset bytes) (fits : itemOffset+n ≤ bytes.size)
    (outputRoom : destOffset+prefixSize n+n ≤ dst.bytes) (outputFits : dst.bytes < wordLimit)
    (long : 56 ≤ n)
    (pc : s.pc = base + 0x448#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    let expected := (encodeBytes (bytes.extract itemOffset (itemOffset+n))).toOption.getD ByteArray.empty
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 5*n+42 ∧
      after.pc = base + 0x4fc#64 ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧
      after.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (prefixSize n+n) ∧
      ByteDelta s.mem after.mem (s.readReg64 .x11) expected ∧ CopyKeepsLoop s after ∧
      (∀ addr n, after.mem.canWrite addr n = s.mem.canWrite addr n) ∧
      (∀ addr n, s.mem.canRead addr n = true → after.mem.canRead addr n = true) ∧
      trace = encodeLongBytesEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n := by
  let addr := s.readReg64 .x11
  let width := byteLength n
  have count : (s.readReg64 .x4).toNat = n := by
    rw [loan.counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt loan.countFits]
  obtain ⟨lead, computeWidth, prelude, ready, live, same, emittedWidth, x3, x4, x11, computedKeeps, widthEvents⟩ :=
    encode_byte_width (ret := ret) pc mapped running code (by rw [count]; exact long)
  let prepared := executeFragment (program base) s encodeByteWidthInstructions
  have countWidth : prepared.readReg64 .x5 = BitVec.ofNat 64 width := by rw [emittedWidth, count]
  have space : destOffset + (1+width) + n ≤ dst.bytes := by
    rwa [prefix_long long] at outputRoom
  have location (i : Nat) (hi : i < 1+width) :
      dst.Contains (prepared.readReg64 .x11 + BitVec.ofNat 64 i) := by
    rw [x11, loan.destArg, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset dst loan.validDestination _ (by omega)
  obtain ⟨atCopy, headerTrace, emit, instructions, bodyPC, active, startCode, prefixCursor, header,
    keepSource, keepCount, writePerms, readPerms, headerKeeps, headerEvents⟩ :=
    EncodeLengthSite.bytes.long_prefix (s := prepared) (ret := ret) long loan.countFits countWidth
      (x4.trans loan.counter) ready (same.symm ▸ mapped) live code
      (fun i hi => by rw [same]; exact loan.writable _ (location i hi))
      (fun i hi => loan.destLoan _ (location i hi))
  have readyLoan : CopyLoan P src dst (dataOffset+itemOffset) (destOffset+(1+width)) n atCopy := by
    refine ⟨loan.validSource, loan.validDestination, loan.separate, loan.sourceRoom, space,
      loan.countFits, keepSource.trans (x3.trans loan.sourceArg), ?_,
      keepCount.trans (x4.trans loan.counter), ?_, ?_, loan.sourceLoan, loan.destLoan⟩
    · rw [prefixCursor, x11, loan.destArg]
      simp only [BitVec.ofNat_add, BitVec.add_assoc, width]
    · intro a inside
      apply readPerms
      rw [same]
      exact loan.readable a inside
    · intro a inside
      rw [writePerms, same]
      exact loan.writable a inside
  let headerBytes : ByteArray := ⟨#[UInt8.ofNat (183+width)]⟩ ++ bigEndian n
  have length : headerBytes.size = 1+width := by
    simp [headerBytes, ByteArray.size_append, ByteArray.size, bigEndian, width]
  have headBytes : ByteDelta s.mem atCopy.mem addr headerBytes := by
    simpa only [same, x11, EncodeLengthSite.kind, PayloadKind.offset] using header
  have sourceAgreement : RegionAgrees src (machineMemory s) (machineMemory atCopy) := by
    intro a own
    change s.mem.read8 a = atCopy.mem.read8 a
    apply Eq.symm
    apply headBytes.frame
    intro lane hi equal
    apply loan.separate a
    refine ⟨?_, own⟩
    rw [equal]
    have small : lane < 1+width := by rwa [length] at hi
    rw [x11] at location
    exact location lane small
  obtain ⟨after, wire, copy, copied, done, liveDone, loadedDone, finalCursor, copyKeeps, bytesCopied, canWrite, canRead, copyEvents⟩ :=
    encode_copy_payload (ret := ret) readyLoan (layout.transport sourceAgreement) fits bodyPC startCode active code
  have payloadDelta : ByteDelta atCopy.mem after.mem (addr+BitVec.ofNat 64 headerBytes.size)
      (bytes.extract itemOffset (itemOffset+n)) := by
    simpa only [prefixCursor, x11, length] using bytesCopied
  have payloadSize : (bytes.extract itemOffset (itemOffset+n)).size = n := by
    rw [ByteArray.size_extract, Nat.min_eq_left fits]
    omega
  have encoded := headBytes.append payloadDelta (by
    rw [length, payloadSize]
    unfold wordLimit at outputFits
    omega)
  have widthBound : width ≤ 8 := byteLength_le_of_lt (show n < 256^8 from loan.countFits)
  refine ⟨after, _, (computeWidth.append emit).append copy, ?_, done, liveDone, loadedDone, ?_, ?_, (computedKeeps.trans headerKeeps).trans copyKeeps, ?_, ?_, ?_⟩
  · simp only [List.length_append, prelude, instructions]
    omega
  · rw [finalCursor, prefixCursor, x11, prefix_long long]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  · have notLiteral : isSingleLowByte (bytes.extract itemOffset (itemOffset+n)) = false := by
      unfold isSingleLowByte
      rw [dif_neg (by rw [payloadSize]; omega)]
    have wireEq : encodeBytes (bytes.extract itemOffset (itemOffset+n)) =
        .ok (headerBytes ++ bytes.extract itemOffset (itemOffset+n)) := by
      simp [encodeBytes, notLiteral, payloadSize, encode_long_prefix_spec .bytes long loan.countFits,
        headerBytes, width, PayloadKind.offset, bind, Except.bind, pure, Except.pure]
    rw [wireEq]
    exact encoded
  · intro a n
    rw [canWrite, writePerms, same]
  · intro a n read
    apply canRead
    apply readPerms
    rwa [same]
  · rw [widthEvents, headerEvents, copyEvents, computedKeeps.stack, loan.counter]
    simp only [encodeLongBytesEvents, BitVec.add_assoc, List.append_assoc]
    have finalSP : atCopy.sp = s.sp := headerKeeps.stack.trans computedKeeps.stack
    rw [finalSP]
    rw [keepSource, x3, prefixCursor, x11]
    rfl

end Rlp.ARM64
