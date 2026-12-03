import RlpProofs.RISCV64.EncodeShortPieces
import RlpProofs.RISCV64.EncodeLongFromChoice
import RlpProofs.RISCV64.EncodeDispatchScope

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference
open EthLib.Base.ByteOrder
open EthLib.Serialization.Rlp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def encodedLeaf (data : ByteArray) : ByteArray :=
  (encodeBytes data).toOption.getD ByteArray.empty

private theorem singleton_payload (data : ByteArray) (one : data.size = 1) :
    ⟨#[data[0]'(by omega)]⟩ = data := by
  apply ByteArray.ext
  apply Array.ext
  · simpa only [ByteArray.size] using one.symm
  · intro i h1 h2
    change i < 1 at h1
    have zero : i = 0 := by omega
    subst i
    rfl

private theorem singleton_low_iff (data : ByteArray) (one : data.size = 1) :
    isSingleLowByte data = true ↔ (data[0]'(by omega)).toNat < 128 := by
  simp only [isSingleLowByte, dif_pos one, decide_eq_true_eq]
  rfl

private theorem leaf_prep_keeps {r : Reg}
    (held : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
    r ≠ 6#5 ∧ r ∉ [5#5,6#5] ∧ r ∉ [14#5,15#5] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at held ⊢
  tauto

def encodeShortBytesTraceSites (src dst : Addr) (n : Nat) : List MeasureEventSite :=
  EncodeShortPrefix.bytes.traceSites dst ++ encodeCopyFinishEvents src (dst + 1#64) n

def encodeNonrawLeafTraceSites (src dst : Addr) (n : Nat) : List MeasureEventSite :=
  bareSites [0x8a,0x8e] ++
    if n < 56 then encodeShortBytesTraceSites src dst n else encodeLongByteBranchTraceSites src dst n

def encodeLeafAfterLoadTraceSites (src dst : Addr) (n : Nat) (raw : Bool) : List MeasureEventSite :=
  if n = 1 then encoderSingletonCheckSites src ++
    if raw then encoderSingletonEmitSites dst else encodeNonrawLeafTraceSites src dst n
  else encodeNonrawLeafTraceSites src dst n

theorem encode_nonraw_leaf (s : CPU) {c : Call} {p : Placement} {data : ByteArray}
    (pc : s.pc = Routine.encode.address p.code.base + 0x8a#64)
    (prefixed : isSingleLowByte data = false)
    (fits : data.size < wordLimit) (encodedFits : (encodedLeaf data).size < wordLimit)
    (length : s.reg 14#5 = BitVec.ofNat 64 data.size)
    (input : BytesAt s.mem.read8 (s.reg 15#5) 0 data)
    (separate : ∀ i < data.size, ∀ j < (encodedLeaf data).size,
      s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j)
    (read : ∀ i < data.size, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < (encodedLeaf data).size,
      AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    Nonempty (EncodePiecePath c p s (encodedLeaf data) 0x138 (74 + 6 * data.size)
      (encodeNonrawLeafTraceSites (s.reg 15#5) (s.reg 10#5) data.size)) := by
  let next := applySites s encodeLeafHeaderChoice
  have code := encode_leaf_choice_control s pc
  have grant : AuthorizedRows c p (positionRows s encodeLeafHeaderChoice) :=
    encoder_fetch_rows s _ rfl
  obtain ⟨chosen,mem,stable⟩ := encode_leaf_choice_effect s length fits
  have byteLengthReg : next.reg 14#5 = BitVec.ofNat 64 data.size :=
    (stable _ (by decide)).trans length
  have src : next.reg 15#5 = s.reg 15#5 := stable _ (by decide)
  have dst : next.reg 10#5 = s.reg 10#5 := stable _ (by decide)
  have bytes : BytesAt next.mem.read8 (next.reg 15#5) 0 data := by rw [mem,src]; exact input
  have keep (r : Reg) (held : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
      next.reg r = s.reg r := stable r (leaf_prep_keeps held).1
  by_cases short : data.size < 56
  · have shortPC : next.pc = Routine.encode.address p.code.base + 0x92#64 := by
      rw [chosen, if_pos short, pc, BitVec.add_assoc] <;> rfl
    have size : (encodedLeaf data).size = 1 + data.size := by
      rw [encodedLeaf, encode_short_wire_bytes data short prefixed]
      change (encodeShortBodyBytes data).size = _
      rw [encodeShortBodyBytes,ByteArray.size_append]
      rfl
    obtain ⟨path⟩ := encode_short_byte_piece next (c := c) (p := p) shortPC short prefixed
      byteLengthReg bytes (by rw [src,dst,← size]; exact separate)
      (by rw [src]; exact read) (by rw [dst,← size]; exact write)
    have ready := path.prepend code (show (positionRows s encodeLeafHeaderChoice).length ≤ 2 by
      change 2 ≤ 2; decide) grant (encode_leaf_header_choice_trace s pc) mem keep
    exact ⟨by simpa only [encodeNonrawLeafTraceSites,if_pos short,encodeShortBytesTraceSites,src,dst] using
      ready.widen (by omega)⟩
  · have long : 56 ≤ data.size := by omega
    have longPC : next.pc = Routine.encode.address p.code.base + 0x9e#64 := by
      rw [chosen, if_neg short, pc, BitVec.add_assoc] <;> rfl
    have size : (encodedLeaf data).size = 1 + byteLength data.size + data.size := by
      rw [encodedLeaf]
      simp only [encodeBytes, prefixed, Bool.false_eq_true, if_false,
        encode_long_wire_prefix .bytes long fits, bind, Except.bind, pure, Except.pure,
        Except.toOption, Option.getD, ByteArray.size_append]
      change 1 + (toBE (byteLength data.size) data.size).toArray.size + data.size = _
      simp
    obtain ⟨path⟩ := encode_long_byte_branch next (c := c) (p := p) longPC long
      (by rwa [size] at encodedFits) byteLengthReg bytes
      (by rw [src,dst,← size]; exact separate) (by rw [src]; exact read)
      (by rw [dst,← size]; exact write)
    have ready := path.prepend code (show (positionRows s encodeLeafHeaderChoice).length ≤ 2 by
      change 2 ≤ 2; decide) grant (encode_leaf_header_choice_trace s pc) mem keep
    exact ⟨by simpa only [encodeNonrawLeafTraceSites,if_neg short,src,dst] using ready.widen (by omega)⟩

theorem encode_leaf_after_load (s : CPU) {c : Call} {p : Placement} {data : ByteArray}
    (pc : s.pc = Routine.encode.address p.code.base + (if data.size = 1 then 0x76#64 else 0x8a#64))
    (fits : data.size < wordLimit) (encodedFits : (encodedLeaf data).size < wordLimit)
    (length : s.reg 14#5 = BitVec.ofNat 64 data.size)
    (input : BytesAt s.mem.read8 (s.reg 15#5) 0 data)
    (separate : ∀ i < data.size, ∀ j < (encodedLeaf data).size,
      s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j)
    (read : ∀ i < data.size, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < (encodedLeaf data).size,
      AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    Nonempty (EncodePiecePath c p s (encodedLeaf data) 0x138 (77 + 6 * data.size)
      (encodeLeafAfterLoadTraceSites (s.reg 15#5) (s.reg 10#5) data.size (isSingleLowByte data))) := by
  by_cases one : data.size = 1
  · let next := applySites s encodeSingletonCheck
    let byte := (data[0]'(by omega)).toBitVec
    have current : s.pc = Routine.encode.address p.code.base + 0x76#64 := by rwa [if_pos one] at pc
    have code := encode_singleton_check_control s current
    have firstRead : AccessAuthorized c p (.read (s.reg 15#5) .byte) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using read 0 (by omega)
    have grant := encode_singleton_check_operands s firstRead
    have loaded : s.mem.read8 (s.reg 15#5) = byte := by
      simpa only [Nat.zero_add,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using input ⟨0,by omega⟩
    obtain ⟨which,selected,mem⟩ := encode_singleton_check_effect s byte loaded
    have keep (r : Reg) (untouched : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
        next.reg r = s.reg r := encode_singleton_check_frame s r (leaf_prep_keeps untouched).2.1
    have src : next.reg 15#5 = s.reg 15#5 := encode_singleton_check_frame s _ (by decide)
    have dst : next.reg 10#5 = s.reg 10#5 := encode_singleton_check_frame s _ (by decide)
    have cost : (positionRows s encodeSingletonCheck).length ≤ 3 := by change 3 ≤ 3; decide
    by_cases low : byte.toNat < 128
    · have chosen : next.pc = Routine.encode.address p.code.base + 0x82#64 := by
        rw [which,if_pos low,current,BitVec.add_assoc] <;> rfl
      have raw : isSingleLowByte data = true := (singleton_low_iff data one).mpr low
      have onlyByte : encodedLeaf data = ⟨#[UInt8.ofBitVec byte]⟩ := by
        rw [encodedLeaf,encode_raw_wire_byte data raw]
        simp only [Except.toOption,Option.getD,byte,UInt8.ofBitVec_toBitVec]
        exact (singleton_payload data one).symm
      have granted : AccessAuthorized c p (.write (next.reg 10#5) .byte) := by
        rw [dst]
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
          write 0 (by rw [onlyByte]; change 0 < 1; decide)
      obtain ⟨path⟩ := encode_singleton_piece next byte chosen selected granted
      rw [onlyByte]
      have ready := path.prepend code cost grant (encode_singleton_check_trace s current) mem keep
      exact ⟨by simpa only [encodeLeafAfterLoadTraceSites,if_pos one,raw,if_true,dst] using
        ready.widen (by omega)⟩
    · have chosen : next.pc = Routine.encode.address p.code.base + 0x8a#64 := by
        rw [which,if_neg low,current,BitVec.add_assoc] <;> rfl
      have no : isSingleLowByte data = false := by
        cases exactBool : isSingleLowByte data
        · rfl
        · exact False.elim (low ((singleton_low_iff data one).mp exactBool))
      have keepLen : next.reg 14#5 = BitVec.ofNat 64 data.size :=
        (encode_singleton_check_frame s _ (by decide)).trans length
      obtain ⟨path⟩ := encode_nonraw_leaf next (c := c) (p := p) chosen no fits encodedFits keepLen
        (by rw [src,mem]; exact input) (by rw [src,dst]; exact separate) (by rw [src]; exact read)
        (by rw [dst]; exact write)
      have ready := path.prepend code cost grant (encode_singleton_check_trace s current) mem keep
      exact ⟨by simpa only [encodeLeafAfterLoadTraceSites,if_pos one,no,Bool.false_eq_true,if_false,src,dst] using
        ready.widen (by omega)⟩
  · have chosen : s.pc = Routine.encode.address p.code.base + 0x8a#64 := by rwa [if_neg one] at pc
    have no : isSingleLowByte data = false := by simp [isSingleLowByte,one]
    obtain ⟨path⟩ := encode_nonraw_leaf s (c := c) (p := p) chosen no fits encodedFits length input separate read write
    exact ⟨by simpa only [encodeLeafAfterLoadTraceSites,if_neg one] using path.widen (by omega)⟩

#print axioms encode_nonraw_leaf
#print axioms encode_leaf_after_load

end Rlp.RISCV64
