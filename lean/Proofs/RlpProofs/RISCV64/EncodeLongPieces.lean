import RlpProofs.RISCV64.EncodeNativePiece
import RlpProofs.RISCV64.EncodeCopyScope
import RlpProofs.RISCV64.EncodeLongPrefix
import RlpProofs.RISCV64.EncodeDigitOperands
import RlpProofs.RISCV64.EncodePrefixTrace
import RlpProofs.RISCV64.EncodeCopyTrace

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference
open EthLib.Base.ByteOrder
open EthLib.Serialization.Rlp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem EncodeDigitStream.prefix_size (stream : EncodeDigitStream) {value : Nat}
    (long : 56 ≤ value) (fits : value < wordLimit) :
    (stream.prefixBytes value).size = 1 + byteLength value := by
  rw [EncodeDigitStream.prefixBytes, encode_long_wire_prefix _ long fits]
  simp only [Except.toOption, Option.getD, ByteArray.size_append]
  change 1 + (toBE (byteLength value) value).toArray.size = 1 + byteLength value
  simp

def EncodeDigitStream.prefixTraceSites (stream : EncodeDigitStream) (dest : Addr) (n : Nat) :
    List MeasureEventSite :=
  stream.markerTraceSites dest ++ stream.traceSites (dest + 1#64) n

theorem EncodeDigitStream.long_prefix_scope (stream : EncodeDigitStream) (s : CPU)
    {c : Call} {p : Placement} {value : Nat}
    (long : 56 ≤ value) (fits : value < wordLimit)
    (pc : s.pc = Routine.encode.address p.code.base + BitVec.ofNat 64 (stream.offset - 14))
    (word : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (width : s.reg 7#5 = BitVec.ofNat 64 (byteLength value))
    (write : ∀ i < 1 + byteLength value,
      AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    ∃ path : EncodePiecePath c p s (stream.prefixBytes value) (stream.offset + 16)
      (4 + 5 * byteLength value) (stream.prefixTraceSites (s.reg 10#5) (byteLength value)),
      ∀ r, r ∉ [5#5,10#5,stream.shiftRegister] → path.final.reg r = s.reg r := by
  obtain ⟨rows,out,control,used,exit,cursor,_,mem,shape,regs⟩ :=
    stream.long_prefix s long fits pc word width
  let next := applySites s stream.markerSites
  obtain ⟨arrived,nextPtr,bits,valueReg,_⟩ := stream.marker_effect s width
  have widthFits : byteLength value ≤ 8 := byteLength_le_of_lt (show value < 256^8 from fits)
  have lead : AccessAuthorized c p (.write (s.reg 10#5) .byte) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using write 0 (by omega)
  have tail : ∀ i < byteLength value, AccessAuthorized c p (.write (next.reg 10#5 + BitVec.ofNat 64 i) .byte) := by
    intro i within
    change AccessAuthorized c p (.write ((applySites s stream.markerSites).reg 10#5 + BitVec.ofNat 64 i) .byte)
    rw [nextPtr,encoder_byte_offset_succ]
    exact write (i + 1) (by omega)
  refine ⟨{
    final := out
    rows := rows
    control := control
    within := by rw [used]
    grants := ?_
    trace := ?_
    exits := exit
    cursor := cursor
    memory := mem
    stable := ?_ }, regs⟩
  · rw [shape]
    exact (stream.marker_authorized s lead).append
      (stream.loop_operands (byteLength value) next widthFits fits (valueReg.trans word) bits tail)
  · have nextPC : next.pc = Routine.encode.address p.code.base + BitVec.ofNat 64 stream.offset := by
      rw [arrived,pc,BitVec.add_assoc]
      cases stream <;> rfl
    have more := stream.loop_trace (byteLength value) next widthFits fits (valueReg.trans word) bits nextPC
    have ptr : next.reg 10#5 = s.reg 10#5 + 1#64 := nextPtr
    rw [ptr] at more
    rw [shape]
    simpa only [EncodeDigitStream.prefixTraceSites,blockObservations,List.map_append] using
      congrArg₂ List.append (stream.marker_trace s pc) more
  · intro r kept
    apply regs
    intro edited
    apply kept
    cases stream <;> simp only [EncodeDigitStream.shiftRegister,List.mem_cons,List.not_mem_nil,or_false] at edited ⊢ <;>
      tauto

def encodeLongBytesTraceSites (src dst : Addr) (n : Nat) : List MeasureEventSite :=
  EncodeDigitStream.bytes.prefixTraceSites dst (byteLength n) ++
    encodeCopyFinishEvents src (dst + BitVec.ofNat 64 (1 + byteLength n)) n

theorem encode_long_bytes_piece (s : CPU) {c : Call} {p : Placement} {data : ByteArray}
    (pc : s.pc = Routine.encode.address p.code.base + 0xac#64)
    (long : 56 ≤ data.size) (fits : 1 + byteLength data.size + data.size < wordLimit)
    (length : s.reg 14#5 = BitVec.ofNat 64 data.size)
    (width : s.reg 7#5 = BitVec.ofNat 64 (byteLength data.size))
    (input : BytesAt s.mem.read8 (s.reg 15#5) 0 data)
    (separated : ∀ i < data.size, ∀ j < 1 + byteLength data.size + data.size,
      s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j)
    (read : ∀ i < data.size, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < 1 + byteLength data.size + data.size,
      AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    Nonempty (EncodePiecePath c p s ((encodeBytes data).toOption.getD ByteArray.empty)
      0x138 (6 + 5 * byteLength data.size + 6 * data.size)
      (encodeLongBytesTraceSites (s.reg 15#5) (s.reg 10#5) data.size)) := by
  let stream := EncodeDigitStream.bytes
  let before := stream.prefixBytes data.size
  have size : before.size = 1 + byteLength data.size := stream.prefix_size long (by omega)
  have sourceFits : data.size < 2^64 := by
    change 1 + byteLength data.size + data.size < 2^64 at fits
    omega
  obtain ⟨headerPath,strongRegs⟩ := stream.long_prefix_scope s long sourceFits pc length width
    (fun i inside => write i (by omega))
  let mid := headerPath.final
  have ptr : mid.reg 15#5 = s.reg 15#5 := strongRegs _ (by decide)
  have count : mid.reg 14#5 = BitVec.ofNat 64 data.size :=
    (strongRegs _ (by decide)).trans length
  have cursor := headerPath.cursor
  have advance (i : Nat) :
      mid.reg 10#5 + BitVec.ofNat 64 i = s.reg 10#5 + BitVec.ofNat 64 (before.size + i) := by
    change headerPath.final.reg 10#5 + BitVec.ofNat 64 i = _
    rw [cursor,BitVec.add_assoc,← BitVec.ofNat_add]
  have source (i : Nat) (within : i < data.size) :
      mid.mem.read8 (mid.reg 15#5 + BitVec.ofNat 64 i) = data[i].toBitVec := by
    rw [ptr]
    have outside := headerPath.memory.preserves _ (fun j inside => separated i within j (by
      change j < before.size at inside
      omega))
    rw [read8_of_cell _ outside]
    simpa only [Nat.zero_add] using input ⟨i,within⟩
  have apart (i : Nat) (hi : i < data.size) (j : Nat) (hj : j < data.size) :
      mid.reg 15#5 + BitVec.ofNat 64 i ≠ mid.reg 10#5 + BitVec.ofNat 64 j := by
    rw [ptr,advance]
    exact separated i hi _ (by omega)
  obtain ⟨rows,out,copy,used,finished,toEnd,_,kept,written,unchanged,observed⟩ :=
    encode_copy_finish data.size mid sourceFits count headerPath.exits apart
  have copyAuth := encode_copy_finish_operands data.size mid (c := c) (p := p)
    (fun i hi => by rw [ptr]; exact read i hi)
    (fun i hi => by rw [advance]; exact write _ (by omega))
  have copyMem : EncodePieceMemory (mid.reg 10#5) mid.mem out.mem data := by
    refine ⟨?_,unchanged⟩
    rintro ⟨i,within⟩
    simpa only [Nat.zero_add] using (written i within).trans (source i within)
  have exactly : (encodeBytes data).toOption.getD ByteArray.empty = before ++ data := by
    have notBare : isSingleLowByte data = false := by simp [isSingleLowByte, show data.size ≠ 1 by omega]
    simp [encodeBytes, notBare, before, EncodeDigitStream.prefixBytes, stream, EncodeDigitStream.payloadKind,
      encode_long_wire_prefix .bytes long sourceFits, bind, Except.bind, pure, Except.pure,
      Except.toOption, Option.getD]
  rw [exactly]
  refine ⟨{
    final := out
    rows := headerPath.rows ++ rows
    control := headerPath.control.append copy
    within := ?_
    grants := headerPath.grants.append (by rw [observed]; exact copyAuth)
    trace := ?_
    exits := finished
    cursor := ?_
    memory := ?_
    stable := ?_ }⟩
  · rw [List.length_append]
    have top := headerPath.within
    omega
  · have tail := encode_copy_finish_trace data.size mid sourceFits count headerPath.exits
    have dest : mid.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 (1 + byteLength data.size) := by
      change headerPath.final.reg 10#5 = _
      rw [cursor,size]
    rw [ptr,dest] at tail
    rw [observed]
    simpa only [encodeLongBytesTraceSites,blockObservations,List.map_append] using
      congrArg₂ List.append headerPath.trace tail
  · rw [toEnd,cursor,BitVec.add_assoc,← BitVec.ofNat_add,ByteArray.size_append]
  · apply headerPath.memory.append
    · have midCursor : mid.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 before.size := cursor
      rw [midCursor] at copyMem
      exact copyMem
    · change before.size + data.size < 2^64
      rw [size]
      exact fits
  · intro r stable
    refine (kept r ?_).trans (headerPath.stable r stable)
    intro wrote
    apply stable
    simp only [List.mem_cons,List.not_mem_nil,or_false] at wrote ⊢
    tauto

#print axioms EncodeDigitStream.long_prefix_scope
#print axioms encode_long_bytes_piece

end Rlp.RISCV64
