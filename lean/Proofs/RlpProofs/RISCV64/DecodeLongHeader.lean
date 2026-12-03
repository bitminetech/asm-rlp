import RlpProofs.RISCV64.DecodeLongPayload

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Rlp.Layout Rlp.Reference EthLib.Serialization.Rlp

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem decode_long_header {s : CPU} {base source : Addr} {input : ByteArray} {pos stop width : Nat}
    (here : pos < stop) (bound : stop ≤ input.size) (size : input.size < 2^64)
    (positive : 0 < width) (small : width ≤ 8) (k : Kind) (root : Bool)
    (prefixed : ¬input[pos]'(by omega) < 0x80) (kind : prefixKind input[pos] = k)
    (widthEq : prefixTag input[pos]-55 = width)
    (pc : s.pc = decodeAt base (if k = .bytes then 0x98 else 0xc2))
    (wire : BytesAt s.mem.read8 source 0 input) (cursor : s.reg 17#5 = BitVec.ofNat 64 pos)
    (data : s.reg 12#5 = source) (rem : s.reg 28#5 = BitVec.ofNat 64 (stop-pos))
    (tag : s.reg 29#5 = BitVec.ofNat 64 ((if k = .bytes then 183 else 247)+width))
    (top : s.reg 7#5 ≠ 0#64 ↔ root = true) :
    let path := decodeLongParts input pos stop width root k bound
    DecodeWalkReady base s path ∧ DecodeHeadAt base (decodeWalk s path) (headerResult (readHeader input pos stop here bound root)) := by
  have projected := read_long_header input here bound root k width positive prefixed kind widthEq
  dsimp only
  rw [projected]
  let opened := [decodeLongEntry k,.widthGuard]
  let t := decodeWalk s opened
  obtain ⟨ready,tp,tw,mode,tm,tk⟩ := decode_long_open here (by omega) small k pc rem tag
  by_cases fit : pos+1+width ≤ stop
  · have inside : pos+1 < input.size := by omega
    have leadingPC : t.pc = decodeAt base 0xcc := by simpa [fit] using tp
    have leading : DecodeWalkReady base t [.leadingLengthByte] := ⟨leadingPC,trivial⟩
    let v := DecodePart.leadingLengthByte.after t
    obtain ⟨vp,ptr,vm,vk⟩ := decode_long_first_digit inside leadingPC
      ((tk _ (by decide) (by decide)).trans data) ((tk _ (by decide) (by decide)).trans cursor) (tm ▸ wire)
    by_cases zero : input[pos+1] = 0
    · have firstZero : input[pos+1]! = 0 := by simpa only [getElem!_pos input (pos+1) inside] using zero
      have finish : v.pc = decodeAt base 0x1ca := by simpa [firstZero] using vp
      simp only [decodeLongParts,dif_pos fit,if_pos firstZero,if_pos zero,List.append_nil]
      exact ⟨ready.append leading,by rw [decode_walk_append]; exact finish⟩
    · have firstNonzero : input[pos+1]! ≠ 0 := by simpa only [getElem!_pos input (pos+1) inside] using zero
      have startPC : v.pc = decodeAt base 0xda := by simpa [firstNonzero] using vp
      have vw : v.reg 31#5 = BitVec.ofNat 64 width := (vk _ (by decide) (by decide)).trans tw
      have vt : v.reg 11#5 = (if k = .bytes then 1#64 else 2#64) := (vk _ (by decide) (by decide)).trans mode
      have saved (r : Reg) (a : r ≠ 11#5) (b : r ≠ 31#5) (c : r ≠ 10#5) (d : r ≠ 30#5) :
          v.reg r = s.reg r := (vk _ c d).trans (tk _ a b)
      have isRoot : v.reg 7#5 ≠ 0#64 ↔ root = true := by
        rw [saved _ (by decide) (by decide) (by decide) (by decide)]; exact top
      obtain ⟨tail,ends⟩ := decode_long_payload fit bound size positive small k root startPC (vm ▸ tm ▸ wire)
        ptr ((saved _ (by decide) (by decide) (by decide) (by decide)).trans cursor) vw
        ((saved _ (by decide) (by decide) (by decide) (by decide)).trans rem) vt isRoot
      have sameSpace : stop-pos-1-width = stop-(pos+1+width) := by omega
      simp only [decodeLongParts,dif_pos fit,if_neg firstNonzero,if_neg zero,sameSpace]
      refine ⟨ready.append (leading.append tail),?_⟩
      rw [decode_walk_append,decode_walk_append]
      exact ends
  · have truncated : t.pc = decodeAt base 0x1be := by simpa [fit] using tp
    simp only [decodeLongParts,dif_neg fit,List.append_nil]
    exact ⟨ready,truncated⟩

end Rlp.RISCV64
