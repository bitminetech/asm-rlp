import RlpProofs.RISCV64.EncodeLongLead
import RlpProofs.RISCV64.EncodeDigitsBE
import RlpProofs.RISCV64.EncodeWireBytes
import RlpProofs.RISCV64.EncodeDigitFrame

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open EthLib.Base.ByteOrder
open EthLib.Serialization.Rlp
open Rlp.Reference (wordLimit)

set_option maxRecDepth 16384
set_option maxHeartbeats 950000

def EncodeDigitStream.payloadKind : EncodeDigitStream → PayloadKind
  | .bytes => .bytes
  | .list => .list

def EncodeDigitStream.prefixBytes (stream : EncodeDigitStream) (value : Nat) : ByteArray :=
  (lengthPrefix stream.payloadKind value).toOption.getD ByteArray.empty

theorem EncodeDigitStream.digit_piece_memory (stream : EncodeDigitStream) (width : Nat) (s : CPU)
    {value : Nat} (widthFits : width ≤ 8) (valueFits : value < 2^64)
    (word : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (bits : s.reg stream.shiftRegister = BitVec.ofNat 64 (8*width)) :
    EncodePieceMemory (s.reg 10#5) s.mem (stream.run width s).mem ⟨(toBE width value).toArray⟩ := by
  refine ⟨?_,?_⟩
  · rintro ⟨i,proper⟩
    have within : i < width := by simpa [ByteArray.size] using proper
    simpa only [Nat.zero_add] using stream.emitted_toBE width s widthFits valueFits word bits i within
  · intro a outside
    have ev := stream.loop_memory width s widthFits valueFits word bits
    exact ev.2.2.2.2 a (fun i within => outside i (by simpa [ByteArray.size] using within))

theorem EncodeDigitStream.long_prefix (stream : EncodeDigitStream) (s : CPU)
    {base : Addr} {value : Nat} (long : 56 ≤ value) (fits : value < wordLimit)
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 (stream.offset - 14))
    (word : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (width : s.reg 7#5 = BitVec.ofNat 64 (byteLength value)) :
    ∃ rows out, ControlPath .encode base s rows out ∧
      rows.length = 4 + 5 * byteLength value ∧
      out.pc = Routine.encode.address base + BitVec.ofNat 64 (stream.offset + 16) ∧
      out.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 (stream.prefixBytes value).size ∧
      out.reg stream.valueRegister = s.reg stream.valueRegister ∧
      EncodePieceMemory (s.reg 10#5) s.mem out.mem (stream.prefixBytes value) ∧
      rows = positionRows s stream.markerSites ++
        stream.rows (byteLength value) (applySites s stream.markerSites) ∧
      (∀ r, r ∉ [5#5,10#5,stream.shiftRegister] → out.reg r = s.reg r) := by
  let w := byteLength value
  let next := applySites s stream.markerSites
  let out := stream.run w next
  have maximum : w ≤ 8 := byteLength_le_of_lt (show value < 256^8 from fits)
  have positive : w ≠ 0 := Nat.ne_of_gt (byteLength_pos (by omega))
  obtain ⟨arrived, cursor, bits, valueReg, stored⟩ := stream.marker_effect s width
  have nextPC : next.pc = Routine.encode.address base + BitVec.ofNat 64 stream.offset := by
    rw [arrived, pc, BitVec.add_assoc]
    cases stream <;> rfl
  obtain ⟨loop, ending⟩ := stream.loop_control w next maximum fits (valueReg.trans word) bits nextPC
  have marker := stream.marker_one_byte s width
  have digits := stream.digit_piece_memory w next maximum fits (valueReg.trans word) bits
  have showPrefix : stream.prefixBytes value =
      ⟨#[UInt8.ofBitVec ((BitVec.ofNat 64 stream.marker + BitVec.ofNat 64 w).setWidth 8)]⟩ ++
      ⟨(toBE w value).toArray⟩ := by
    have markerEq : stream.payloadKind.offset + 55 = stream.marker := by cases stream <;> rfl
    rw [EncodeDigitStream.prefixBytes, encode_long_wire_prefix stream.payloadKind long fits, markerEq]
    rfl
  have sameSize : (stream.prefixBytes value).size = 1 + w := by
    simp [showPrefix, ByteArray.size]
  have together : EncodePieceMemory (s.reg 10#5) s.mem out.mem (stream.prefixBytes value) := by
    rw [showPrefix]
    apply marker.append ?_ ?_
    · have advance : next.reg 10#5 = s.reg 10#5 + 1#64 := cursor
      rw [advance] at digits
      simpa [ByteArray.size] using digits
    · simp [ByteArray.size]
      omega
  have last := stream.loop_memory w next maximum fits (valueReg.trans word) bits
  refine ⟨_,out,(stream.marker_control s pc).append loop, ?_, ?_, ?_,
    last.2.2.1.trans valueReg, together, rfl, fun r excludes =>
      (stream.loop_frame w next r excludes).trans (stream.marker_frame s r excludes)⟩
  · rw [List.length_append, stream.rows_count]
    have pieces : (positionRows s stream.markerSites).length = 4 := by cases stream <;> rfl
    rw [pieces]
  · rw [if_neg positive] at ending
    exact ending
  · rw [last.1, cursor, sameSize, BitVec.add_assoc]
    change s.reg 10#5 + (BitVec.ofNat 64 1 + BitVec.ofNat 64 w) = _
    rw [← BitVec.ofNat_add]

#print axioms EncodeDigitStream.long_prefix

end Rlp.RISCV64
