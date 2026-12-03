import RlpProofs.RISCV64.DecodeLongOpen
import RlpProofs.RISCV64.DecodeLengthDigits
import RlpProofs.RISCV64.DecodeLongEnd

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Rlp.Layout Rlp.Reference EthLib.Serialization.Rlp

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem decode_long_payload {s : CPU} {base source : Addr} {input : ByteArray} {pos stop width : Nat}
    (room : pos+1+width ≤ stop) (bound : stop ≤ input.size) (size : input.size < 2^64)
    (positive : 0 < width) (small : width ≤ 8) (k : Kind) (root : Bool)
    (pc : s.pc = decodeAt base 0xda) (wire : BytesAt s.mem.read8 source 0 input)
    (pointer : s.reg 10#5 = source+BitVec.ofNat 64 (pos+1))
    (cursor : s.reg 17#5 = BitVec.ofNat 64 pos) (wreg : s.reg 31#5 = BitVec.ofNat 64 width)
    (rem : s.reg 28#5 = BitVec.ofNat 64 (stop-pos)) (mode : s.reg 11#5 = if k = .bytes then 1#64 else 2#64)
    (top : s.reg 7#5 ≠ 0#64 ↔ root = true) :
    let n := readBigEndian input (pos+1) width 0 (by omega)
    let space := stop-(pos+1+width)
    let path := [DecodePart.lengthStart] ++ List.replicate width .lengthDigit ++ decodeLongEndParts root k n space
    DecodeWalkReady base s path ∧ DecodeHeadAt base (decodeWalk s path)
      (if root = true ∧ n < 56 then .error .nonCanonical
       else if space < n then .error .truncated
       else if root = true ∧ n < space then .error .trailingBytes
       else if n < 56 then .error .nonCanonical else .item k (pos+1+width) n) := by
  let d := List.replicate width DecodePart.lengthDigit
  let t := DecodePart.lengthStart.after s
  let u := decodeWalk t d
  have inputRoom : pos+1+width ≤ input.size := by omega
  let n := readBigEndian input (pos+1) width 0 inputRoom
  let space := stop-(pos+1+width)
  obtain ⟨tp,te,tz,tm,tkeep⟩ := decode_length_start (source:=source) pos width pc pointer wreg
  have npos : width ≠ 0 := by omega
  have dp : t.pc = decodeAt base (if width = 0 then 0xf0 else 0xe0) := by simpa [npos] using tp
  have beg : t.reg 10#5 = source+BitVec.ofNat 64 (pos+1) := (tkeep _ (by decide) (by decide)).trans pointer
  obtain ⟨ready,up,_,uword,_,ukeep⟩ := decode_length_digits width (s:=t) (base:=base) (pos+1) 0#64 inputRoom size
    (tm ▸ wire) dp beg te tz
  have asNat := readLengthWord_toNat input (pos+1) width inputRoom small
  have lim : n < 2^64 := by
    change readBigEndian input (pos+1) width 0 inputRoom < 2^64
    rw [← asNat]
    exact (readLengthWord input (pos+1) width 0 inputRoom).isLt
  have v : u.reg 30#5 = BitVec.ofNat 64 n := uword.trans (readLengthWord_exact input (pos+1) width 0 inputRoom)
  have keep (r : Reg) (dkeep : r ∉ [10,13,30]) (a : r ≠ 29#5) (b : r ≠ 30#5) : u.reg r = s.reg r :=
    (ukeep r dkeep).trans (tkeep r a b)
  have reg17 := keep 17#5 (by decide) (by decide) (by decide)
  have reg28 := keep 28#5 (by decide) (by decide) (by decide)
  have reg31 := keep 31#5 (by decide) (by decide) (by decide)
  have reg11 := keep 11#5 (by decide) (by decide) (by decide)
  have reg7 := keep 7#5 (by decide) (by decide) (by decide)
  have utop : u.reg 7#5 ≠ 0#64 ↔ root = true := by rw [reg7]; exact top
  obtain ⟨tail,out⟩ := decode_long_end room (by omega) lim k root up (reg17.trans cursor) (reg28.trans rem)
    (reg31.trans wreg) v (reg11.trans mode) utop
  have initialPath : DecodeWalkReady base s [.lengthStart] := ⟨pc,trivial⟩
  have head : DecodeWalkReady base s ([DecodePart.lengthStart] ++ d) := initialPath.append ready
  have join : decodeWalk s ([DecodePart.lengthStart] ++ d) = u := by rw [decode_walk_append]; rfl
  refine ⟨head.append (by rw [join]; exact tail),?_⟩
  rw [decode_walk_append,join]
  exact out

end Rlp.RISCV64
