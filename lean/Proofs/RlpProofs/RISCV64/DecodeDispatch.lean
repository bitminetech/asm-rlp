import RlpProofs.RISCV64.DecodeDispatchEffects
import RlpProofs.RISCV64.DecodeHeaderState
import RlpReference.Layout

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Branch)
open Rlp.Layout

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def decodeDispatchParts (tag : UInt8) : List DecodePart :=
  [.tag] ++ (if tag < 0x80 then [] else [.byteTag] ++
    (if tag.toNat ≤ 0xb7 then [] else [.longBytesTag] ++ (if tag.toNat ≤ 0xbf then [] else [.listTag])))

def decodeHeaderEntry (tag : UInt8) : Nat :=
  if tag < 0x80 then 0x40 else if tag.toNat ≤ 0xb7 then 0x5c else
    if tag.toNat ≤ 0xbf then 0x98 else if tag.toNat ≤ 0xf7 then 0xa8 else 0xc2

def decodeDispatchEvents (base source : Addr) (i : Nat) (tag : UInt8) :=
  ([⟨0x2c,[],[]⟩,⟨0x30,[],[]⟩,readSite 0x34 (source+BitVec.ofNat 64 i) 1,⟨0x38,[],[]⟩,⟨0x3c,[],[]⟩] ++
    (if tag < 0x80 then [] else bareSites [0x54,0x58] ++
      (if tag.toNat ≤ 0xb7 then [] else bareSites [0x90,0x94] ++
        (if tag.toNat ≤ 0xbf then [] else bareSites [0xa0,0xa4])))).map (MeasureEventSite.atBase (Routine.decode.address base))

theorem decode_extend_byte (b : UInt8) : b.toBitVec.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b.toNat < 2^64 from Nat.lt_trans b.toBitVec.isLt (by decide))]
  rfl

local macro "finish_dispatch" : tactic =>
  `(tactic| simp [*,decodeDispatchParts,decodeHeaderEntry,decodeDispatchEvents,decodeWalk,DecodeWalkReady,
    decodeSites,DecodePart.after_reg,DecodePart.after_pc,DecodePart.after_mem,DecodePart.summary,decodeRegister,
    DecodePart.offset,decodeAt,Branch.taken,bareSites,readSite,MeasureEventSite.atBase,BitVec.add_assoc])

theorem decode_dispatch {base source : Addr} {s : CPU} {input : ByteArray} {i stop : Nat}
    (here : i < stop) (bound : stop ≤ input.size) (size : input.size < 2^64)
    (pc : s.pc = decodeAt base 0x2c) (data : s.reg 12#5 = source)
    (cursor : s.reg 17#5 = BitVec.ofNat 64 i) (endptr : s.reg 5#5 = BitVec.ofNat 64 stop)
    (wire : BytesAt s.mem.read8 source 0 input) :
    let tag := input[i]'(by omega)
    let path := decodeDispatchParts tag
    let out := decodeWalk s path
    DecodeWalkReady base s path ∧ out.pc = decodeAt base (decodeHeaderEntry tag) ∧
      out.reg 28#5 = BitVec.ofNat 64 (stop - i) ∧ out.reg 29#5 = BitVec.ofNat 64 tag.toNat ∧
      decodeSites s path = decodeDispatchEvents base source i tag := by
  have ip : i < input.size := by omega
  let tag := input[i]'ip
  have raw : (s.mem.read8 (source+BitVec.ofNat 64 i)).zeroExtend 64 = BitVec.ofNat 64 tag.toNat := by
    have byte : s.mem.read8 (source+BitVec.ofNat 64 i) = tag.toBitVec := by simpa [tag] using wire ⟨i,ip⟩
    rw [byte,decode_extend_byte]
  have limit : tag.toNat < 2^64 := Nat.lt_trans tag.toBitVec.isLt (by decide)
  have cmp0 := @decode_word_lt tag.toNat 128 limit (by decide)
  have cmp1 := @decode_word_lt 183 tag.toNat (by decide) limit
  have cmp2 := @decode_word_lt 191 tag.toNat (by decide) limit
  have cmp3 := @decode_word_lt 247 tag.toNat (by decide) limit
  have left := @decode_remaining_word i stop (by omega)
  change DecodeWalkReady base s (decodeDispatchParts tag) ∧
    (decodeWalk s (decodeDispatchParts tag)).pc = decodeAt base (decodeHeaderEntry tag) ∧
    (decodeWalk s (decodeDispatchParts tag)).reg 28#5 = BitVec.ofNat 64 (stop - i) ∧
    (decodeWalk s (decodeDispatchParts tag)).reg 29#5 = BitVec.ofNat 64 tag.toNat ∧
    decodeSites s (decodeDispatchParts tag) = decodeDispatchEvents base source i tag
  by_cases low : tag < 0x80
  · have below : tag.toNat < 128 := low
    finish_dispatch
  have high : ¬tag.toNat < 128 := low
  by_cases short : tag.toNat ≤ 183
  · have neg : ¬183 < tag.toNat := by omega
    finish_dispatch
  have gt1 : 183 < tag.toNat := by omega
  by_cases long : tag.toNat ≤ 191
  · have neg : ¬191 < tag.toNat := by omega
    finish_dispatch
  have gt2 : 191 < tag.toNat := by omega
  by_cases lists : tag.toNat ≤ 247
  · have neg : ¬247 < tag.toNat := by omega
    finish_dispatch
  · have gt3 : 247 < tag.toNat := by omega
    finish_dispatch

end Rlp.RISCV64
