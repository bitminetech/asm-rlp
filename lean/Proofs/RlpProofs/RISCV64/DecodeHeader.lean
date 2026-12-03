import RlpProofs.RISCV64.DecodeHeaderTail
import RlpProofs.RISCV64.DecodeLongHeader
import RlpProofs.RISCV64.DecodeShortHeader
import RlpProofs.RISCV64.DecodeLiteralHeader

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-- For an arbitrary nonempty cursor and enclosing limit, the RV64 header
instructions stop at exactly the reference error epilogue or record writer.
The statement covers root and nested error precedence and all length fields. -/
theorem decode_header {s : CPU} {base source : Addr} {input : ByteArray} {pos stop : Nat}
    (here : pos < stop) (bound : stop ≤ input.size) (size : input.size < 2^64) (root : Bool)
    (pc : s.pc = decodeAt base 0x2c) (data : s.reg 12#5 = source)
    (cursor : s.reg 17#5 = BitVec.ofNat 64 pos) (endptr : s.reg 5#5 = BitVec.ofNat 64 stop)
    (wire : BytesAt s.mem.read8 source 0 input) (top : s.reg 7#5 ≠ 0#64 ↔ root = true) :
    let path := decodeHeaderParts input pos stop here bound root
    let out := decodeWalk s path
    DecodeWalkReady base s path ∧ DecodeHeadAt base out (headerResult (readHeader input pos stop here bound root)) ∧
      DecodeHeaderFrame s out := by
  dsimp only
  have frame := decode_walk_header_frame s _ (decode_header_is_header input here bound root)
  refine (fun h => ⟨h.1,h.2,frame⟩) (show DecodeWalkReady base s _ ∧ DecodeHeadAt base _ _ from ?_)
  have ip : pos < input.size := by omega
  let tag := input[pos]'ip
  let t := decodeWalk s (decodeDispatchParts tag)
  obtain ⟨ready,tp,left,byte,_⟩ := decode_dispatch here bound size pc data cursor endptr wire
  have preserved : DecodeHeaderFrame s t :=
    decode_walk_header_frame s _ (decode_dispatch_is_header tag)
  have tcursor : t.reg 17#5 = BitVec.ofNat 64 pos := (preserved.registers 17#5 (by unfold DecodeHeaderSaved; decide)).trans cursor
  have tdata : t.reg 12#5 = source := (preserved.registers 12#5 (by unfold DecodeHeaderSaved; decide)).trans data
  have ttop : t.reg 7#5 ≠ 0#64 ↔ root = true := by rw [preserved.registers 7#5 (by unfold DecodeHeaderSaved; decide)]; exact top
  have twire : BytesAt t.mem.read8 source 0 input := preserved.memory ▸ wire
  rw [decode_header_parts input here bound root,decode_walk_append]
  have join {tail : List DecodePart} (h : DecodeWalkReady base t tail ∧
      DecodeHeadAt base (decodeWalk t tail) (headerResult (readHeader input pos stop here bound root))) :
      DecodeWalkReady base s (decodeDispatchParts tag ++ tail) ∧
        DecodeHeadAt base (decodeWalk t tail) (headerResult (readHeader input pos stop here bound root)) := ⟨ready.append h.1,h.2⟩
  apply join
  have word : tag.toNat < 256 := tag.toBitVec.isLt
  change t.pc = decodeAt base (decodeHeaderEntry tag) at tp
  change t.reg 29#5 = BitVec.ofNat 64 tag.toNat at byte
  by_cases low : tag < 0x80
  · have spec : headerResult (readHeader input pos stop here bound root) =
        (if root && pos+1 != stop then .error .negativeLength else .item .bytes pos 1) := by
      change headerResult (if tag < 0x80 then _ else _) = _
      rw [if_pos low]
      split <;> rfl
    rw [decodeTailParts,if_pos low,spec]
    exact decode_literal_header here (by omega) root (by simpa [decodeHeaderEntry,low] using tp) tcursor left ttop
  have high : 128 ≤ tag.toNat := by have v : ¬tag.toNat < 128 := low; omega
  have pref : ¬input[pos] < 0x80 := low
  by_cases short : tag.toNat ≤ 183
  · have smallTag : tag < 0xc0 := show tag.toNat < 192 by omega
    have kind : prefixKind input[pos] = .bytes := if_pos smallTag
    have tagEq : prefixTag input[pos] = tag.toNat-128 := if_pos smallTag
    have reg : t.reg 29#5 = BitVec.ofNat 64 (128+(tag.toNat-128)) := by rwa [show 128+(tag.toNat-128)=tag.toNat by omega]
    rw [decodeTailParts,if_neg low,if_pos short,read_short_header input here bound root .bytes _ pref kind tagEq (by omega)]
    exact decode_short_header (n:=tag.toNat-128) here bound size .bytes root (by omega) (by simpa [decodeHeaderEntry,low,short] using tp)
      tdata tcursor left reg twire ttop
  by_cases wide : tag.toNat ≤ 191
  · have smallTag : tag < 0xc0 := show tag.toNat < 192 by omega
    have kind : prefixKind input[pos] = .bytes := if_pos smallTag
    have tagEq : prefixTag input[pos] = tag.toNat-128 := if_pos smallTag
    have reg : t.reg 29#5 = BitVec.ofNat 64 (183+(tag.toNat-183)) := by rwa [show 183+(tag.toNat-183)=tag.toNat by omega]
    rw [decodeTailParts,if_neg low,if_neg short,if_pos wide]
    exact decode_long_header (width:=tag.toNat-183) here bound size (by omega) (by omega) .bytes root pref kind (by rw [tagEq]; omega)
      (by simpa [decodeHeaderEntry,low,short,wide] using tp) twire tcursor tdata left reg ttop
  have listTag : ¬tag < 0xc0 := show ¬tag.toNat < 192 by omega
  have kind : prefixKind input[pos] = .list := if_neg listTag
  have tagEq : prefixTag input[pos] = tag.toNat-192 := if_neg listTag
  by_cases lists : tag.toNat ≤ 247
  · have reg : t.reg 29#5 = BitVec.ofNat 64 (192+(tag.toNat-192)) := by rwa [show 192+(tag.toNat-192)=tag.toNat by omega]
    rw [decodeTailParts,if_neg low,if_neg short,if_neg wide,if_pos lists,
      read_short_header input here bound root .list _ pref kind tagEq (by omega)]
    exact decode_short_header (n:=tag.toNat-192) here bound size .list root (by omega) (by simpa [decodeHeaderEntry,low,short,wide,lists] using tp)
      tdata tcursor left reg twire ttop
  · have reg : t.reg 29#5 = BitVec.ofNat 64 (247+(tag.toNat-247)) := by rwa [show 247+(tag.toNat-247)=tag.toNat by omega]
    rw [decodeTailParts,if_neg low,if_neg short,if_neg wide,if_neg lists]
    exact decode_long_header (width:=tag.toNat-247) here bound size (by omega) (by omega) .list root pref kind (by rw [tagEq]; omega)
      (by simpa [decodeHeaderEntry,low,short,wide,lists] using tp) twire tcursor tdata left reg ttop

end Rlp.RISCV64
