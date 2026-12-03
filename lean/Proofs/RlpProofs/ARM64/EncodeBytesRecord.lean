import RlpProofs.ARM64.EncodeBytesSelect
import RlpProofs.ARM64.EncodeLiteralWrite
import RlpProofs.ARM64.EncodeShortPayload
import RlpProofs.ARM64.EncodeLongPayload
import RlpProofs.ARM64.EncodeRecordCommit

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open EthLib.Serialization.Rlp EthLib.Base.ByteOrder

def encodeBytesAtSelectionEvents (base sp source out : Addr) (n : Nat) (byte : UInt8) :
    List Rlp.Baseline.Event :=
  encodeByteSelectionEvents base sp source n byte ++
    match encodeByteRoute n byte with
    | .literal => [encodeByteEvent (base+0x42c#64) sp out, measureEvent (base+0x430#64) sp]
    | .short => encodeShortBytesEvents base sp source out n
    | .long => encodeLongBytesEvents base sp source out n

private theorem singleton_slice {bytes : ByteArray} {start : Nat} (valid : start < bytes.size) :
    bytes.extract start (start+1) = ⟨#[bytes[start]]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · change (bytes.extract start (start+1)).size = 1
    rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]
    omega
  · intro i h0 h1
    have zero : i = 0 := by change i < 1 at h1; omega
    subst i
    change (bytes.extract start (start+1))[0]'h0 = bytes[start]
    simp only [ByteArray.getElem_extract, Nat.add_zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
/-- Select and retire the complete literal, prefixed short or prefixed long
byte-string route, after the actual descriptor load has formed the payload pointer. -/
theorem encode_byte_record_body {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {source out : Region} {bytes : ByteArray} {dataOffset itemOffset outputOffset n : Nat}
    (loan : CopyLoan P source out (dataOffset+itemOffset) outputOffset n s)
    (layout : ByteListAt (machineMemory s) source dataOffset bytes)
    (fits : itemOffset+n ≤ bytes.size) (outputFits : out.bytes < wordLimit)
    (outputRoom : outputOffset +
      ((encodeBytes (bytes.extract itemOffset (itemOffset+n))).toOption.getD ByteArray.empty).size ≤ out.bytes)
    (pc : s.pc = base + 0x418#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    let piece := (encodeBytes (bytes.extract itemOffset (itemOffset+n))).toOption.getD ByteArray.empty
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 5*n+49 ∧
      EncodeCommitted base s after piece ∧
      (∀ a n, after.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeBytesAtSelectionEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n bytes[itemOffset]! := by
  let payload := bytes.extract itemOffset (itemOffset+n)
  let byte := bytes[itemOffset]!
  let piece := (encodeBytes payload).toOption.getD ByteArray.empty
  change outputOffset+piece.size ≤ out.bytes at outputRoom
  have payloadSize : payload.size = n := by
    rw [ByteArray.size_extract, Nat.min_eq_left fits]
    omega
  have firstByte (unit : n = 1) : s.mem.read8 (s.readReg64 .x3) = byte.toBitVec := by
    have index : itemOffset < bytes.size := by omega
    have raw := layout.2 ⟨itemOffset,index⟩
    change s.mem.read8 (source.base + BitVec.ofNat 64 (dataOffset+itemOffset)) = _ at raw
    rw [loan.sourceArg, raw]
    simp [byte, getElem!_pos bytes itemOffset index]
  have permitted (unit : n = 1) : source.Contains (s.readReg64 .x3) := by
    rw [loan.sourceArg]
    exact caller_region_contains_offset source loan.validSource _ (by have := loan.sourceRoom; omega)
  obtain ⟨ready, select, selected, selectLen, readyPC, active, memory, sourceArg, lengthArg, outputArg, literal, kept, selectedEvents⟩ :=
    encode_bytes_select (ret := ret) byte pc mapped running code loan.counter loan.countFits firstByte
      (fun unit => by rw [loan.sourceArg]; simpa only [Nat.add_zero] using loan.readable 0 (by omega)) (fun unit => loan.sourceLoan _ (permitted unit))
  have readyLoan : CopyLoan P source out (dataOffset+itemOffset) outputOffset n ready := by
    refine ⟨loan.validSource, loan.validDestination, loan.separate, loan.sourceRoom, loan.destRoom,
      loan.countFits, sourceArg.trans loan.sourceArg, outputArg.trans loan.destArg,
      lengthArg.trans loan.counter, ?_, ?_, loan.sourceLoan, loan.destLoan⟩
    · intro a h
      rw [memory]
      exact loan.readable a h
    · intro a h
      rw [memory]
      exact loan.writable a h
  have view : ByteListAt (machineMemory ready) source dataOffset bytes := by
    rw [show machineMemory ready = machineMemory s from congrArg Arm64.Memory.read8 memory]
    exact layout
  have selectedCode : (program base).CodeLoaded ready.mem := memory.symm ▸ mapped
  have byteArray (unit : n = 1) : payload = ⟨#[byte]⟩ := by
    have index : itemOffset < bytes.size := by omega
    change bytes.extract itemOffset (itemOffset+n) = ⟨#[byte]⟩
    rw [unit, singleton_slice index]
    simp [byte, getElem!_pos bytes itemOffset index]
  by_cases low : n = 1 ∧ byte < 0x80
  · have route : encodeByteRoute n byte = .literal := by simp [encodeByteRoute, low]
    rw [route] at readyPC
    have atLiteral : ready.pc = base+0x42c#64 := readyPC
    have value := literal route
    have isLiteral : isSingleLowByte payload = true := by
      rw [byteArray low.1]
      have one : (⟨#[byte]⟩ : ByteArray).size = 1 := rfl
      rw [isSingleLowByte, dif_pos one]
      exact decide_eq_true low.2
    have encoded : piece = payload := by simp [piece, encodeBytes, isLiteral] <;> rfl
    have pieceSize : piece.size = 1 := by rw [encoded, payloadSize, low.1]
    have outputOwn : out.Contains (ready.readReg64 .x11) := by
      rw [readyLoan.destArg]
      exact caller_region_contains_offset out loan.validDestination _ (by omega)
    obtain ⟨stored, mappedAfter, live, bytesStored, cursor, untouched, changed, keep⟩ :=
      encode_literal_write (ret := ret) atLiteral selectedCode active code
        (readyLoan.writable _ outputOwn) (readyLoan.destLoan _ outputOwn)
    refine ⟨_, _, selected.append stored, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      ⟨rfl, mappedAfter, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kept.trans keep⟩, ?_, ?_, ?_⟩
    · change _ = s.readReg64 .x11 + BitVec.ofNat 64 piece.size
      exact cursor.trans (by rw [pieceSize, outputArg])
    · exact (kept.trans keep) 12 (by decide) (by decide)
    · exact (kept.trans keep) 13 (by decide) (by decide)
    · exact (kept.trans keep) 14 (by decide) (by decide)
    · exact (kept.trans keep) 15 (by decide) (by decide)
    · exact (kept.trans keep) 16 (by decide) (by decide)
    · change ByteDelta s.mem _ (s.readReg64 .x11) piece
      rw [changed, value, encoded, byteArray low.1, memory, outputArg]
      exact ByteDelta.byte _ _ _
    · intro a extent
      rw [changed, memory]
      exact canWrite_writeSized s.mem .B8 (ready.readReg64 .x11) (ready.readReg64 .x5) a extent
    · intro a extent readable
      rw [changed, memory]
      exact canRead_write8 _ _ _ _ _ readable
    · change _ = encodeBytesAtSelectionEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n byte
      rw [selectedEvents, encodeBytesAtSelectionEvents, route, atLiteral, kept.stack, outputArg]
      simp only [BitVec.add_assoc] <;> rfl
  · have notLiteral : isSingleLowByte payload = false := by
      by_cases unit : n = 1
      · rw [byteArray unit]
        have one : (⟨#[byte]⟩ : ByteArray).size = 1 := rfl
        rw [isSingleLowByte, dif_pos one]
        exact decide_eq_false (fun below => low ⟨unit, below⟩)
      · rw [isSingleLowByte, dif_neg (by rwa [payloadSize])]
    have pieceSize : piece.size = prefixSize n+n := by
      by_cases short : n < 56
      · let header : ByteArray := ⟨#[UInt8.ofNat (n+0x80)]⟩
        have wire : encodeBytes payload = .ok (header ++ payload) := by
          simp [encodeBytes, notLiteral, payloadSize, encode_short_bytes_prefix_spec short, header,
            bind, Except.bind, pure, Except.pure]
        change ((encodeBytes payload).toOption.getD ByteArray.empty).size = _
        rw [wire]
        change (header ++ payload).size = _
        rw [ByteArray.size_append, payloadSize, prefixSize, if_pos short]
        rfl
      · have big : 56 ≤ n := by omega
        let header : ByteArray := ⟨#[UInt8.ofNat (PayloadKind.bytes.offset + 55 + byteLength n)]⟩ ++ bigEndian n
        have wire : encodeBytes payload = .ok (header ++ payload) := by
          simp [encodeBytes, notLiteral, payloadSize, encode_long_prefix_spec .bytes big loan.countFits,
            header, bind, Except.bind, pure, Except.pure]
        change ((encodeBytes payload).toOption.getD ByteArray.empty).size = _
        rw [wire]
        change (header ++ payload).size = _
        rw [ByteArray.size_append, payloadSize, prefix_long big]
        simp [header, ByteArray.size_append, ByteArray.size, bigEndian]
    by_cases short : n < 56
    · have route : encodeByteRoute n byte = .short := by simp [encodeByteRoute, low, short]
      rw [route] at readyPC
      have room : outputOffset+1+n ≤ out.bytes := by
        rw [pieceSize, prefixSize, if_pos short] at outputRoom
        omega
      obtain ⟨after, body, copy, steps, done, live, mappedAfter, advanced, delta, keeps, permits, reads, bodyEvents⟩ :=
        encode_short_payload (ret := ret) readyLoan view fits room short notLiteral readyPC selectedCode active code
      refine ⟨after, _, selected.append copy, ?_,
        ⟨done,mappedAfter,live,?_,?_,?_,?_,?_,?_,?_,kept.trans keeps⟩, ?_, ?_, ?_⟩
      · simp only [List.length_append]; omega
      · change _ = s.readReg64 .x11 + BitVec.ofNat 64 piece.size
        exact advanced.trans (by rw [pieceSize, prefixSize, if_pos short, outputArg])
      · exact (kept.trans keeps) 12 (by decide) (by decide)
      · exact (kept.trans keeps) 13 (by decide) (by decide)
      · exact (kept.trans keeps) 14 (by decide) (by decide)
      · exact (kept.trans keeps) 15 (by decide) (by decide)
      · exact (kept.trans keeps) 16 (by decide) (by decide)
      · simpa only [memory, outputArg] using delta
      · intro a length
        rw [permits, memory]
      · intro a length read
        exact reads a length (by rwa [memory])
      · change _ = encodeBytesAtSelectionEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n byte
        rw [selectedEvents, bodyEvents, encodeBytesAtSelectionEvents, route, kept.stack, sourceArg, outputArg]
    · have route : encodeByteRoute n byte = .long := by simp [encodeByteRoute, low, short]
      rw [route] at readyPC
      have room : outputOffset+prefixSize n+n ≤ out.bytes := by rw [pieceSize] at outputRoom; omega
      obtain ⟨after, body, copy, steps, done, live, mappedAfter, advanced, delta, keeps, permits, reads, bodyEvents⟩ :=
        encode_long_payload (ret := ret) readyLoan view fits room outputFits (by omega)
          readyPC selectedCode active code
      refine ⟨after, _, selected.append copy, ?_,
        ⟨done,mappedAfter,live,?_,?_,?_,?_,?_,?_,?_,kept.trans keeps⟩, ?_, ?_, ?_⟩
      · simp only [List.length_append]; omega
      · change _ = s.readReg64 .x11 + BitVec.ofNat 64 piece.size
        exact advanced.trans (by rw [pieceSize, outputArg])
      · exact (kept.trans keeps) 12 (by decide) (by decide)
      · exact (kept.trans keeps) 13 (by decide) (by decide)
      · exact (kept.trans keeps) 14 (by decide) (by decide)
      · exact (kept.trans keeps) 15 (by decide) (by decide)
      · exact (kept.trans keeps) 16 (by decide) (by decide)
      · simpa only [memory, outputArg] using delta
      · intro a length
        rw [permits, memory]
      · intro a length read
        exact reads a length (by rwa [memory])
      · change _ = encodeBytesAtSelectionEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n byte
        rw [selectedEvents, bodyEvents, encodeBytesAtSelectionEvents, route, kept.stack, sourceArg, outputArg]

end Rlp.ARM64
