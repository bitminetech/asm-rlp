import RlpProofs.RISCV64.DecodeShortEffects
import RlpProofs.RISCV64.DecodeHeaderState
import RlpReference.Layout

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Branch)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem decode_short_tag_value (n bias : Nat) :
    BitVec.ofNat 64 (bias+n) + (-BitVec.ofNat 64 bias) = BitVec.ofNat 64 n := by
  rw [Nat.add_comm,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_right_neg,BitVec.add_zero]

theorem decode_wire_byte {s : CPU} {input : ByteArray} {source : Addr} (i : Nat) (inside : i < input.size)
    (wire : BytesAt s.mem.read8 source 0 input) :
    s.mem.read8 (source+BitVec.ofNat 64 i) = input[i].toBitVec := by simpa using wire ⟨i,inside⟩

theorem decode_byte_low_test (b : UInt8) :
    (b.toBitVec.zeroExtend 64).ult 128#64 = decide (b < 0x80) := by
  change decide ((b.toBitVec.zeroExtend 64).toNat < 128) = decide (b.toNat < 128)
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  rfl

local macro "finish_short" : tactic =>
  `(tactic| simp [*,decodeShortParts,decodeWalk,DecodeWalkReady,DecodePart.after_pc,DecodePart.after_reg,
    DecodePart.after_mem,DecodePart.summary,DecodePart.offset,DecodeHeadAt,DecodeHeaderExit,DecodeExit.offset,
    decodeRegister,Branch.taken,decodeAt,BitVec.add_assoc])

theorem decode_short_header {base source : Addr} {s : CPU} {input : ByteArray} {pos stop n : Nat}
    (here : pos < stop) (bound : stop ≤ input.size) (size : input.size < 2^64)
    (k : Kind) (root : Bool) (small : n ≤ 55)
    (pc : s.pc = decodeAt base (if k = .bytes then 0x5c else 0xa8))
    (data : s.reg 12#5 = source) (cursor : s.reg 17#5 = BitVec.ofNat 64 pos)
    (remain : s.reg 28#5 = BitVec.ofNat 64 (stop-pos))
    (tag : s.reg 29#5 = BitVec.ofNat 64 ((if k = .bytes then 128 else 192)+n))
    (wire : BytesAt s.mem.read8 source 0 input) (top : s.reg 7#5 ≠ 0#64 ↔ root = true) :
    let parts := decodeShortParts input pos stop n root k
    DecodeWalkReady base s parts ∧ DecodeHeadAt base (decodeWalk s parts)
      (if stop-pos ≤ n then .error .truncated
       else if root = true ∧ n+1 < stop-pos then .error .trailingBytes
       else if k = .bytes ∧ n = 1 ∧ input[pos+1]! < 0x80 then .error .nonCanonical
       else .item k (pos+1) n) := by
  have value128 : BitVec.ofNat 64 (128+n)+18446744073709551488#64 = BitVec.ofNat 64 n := decode_short_tag_value n 128
  have value192 : BitVec.ofNat 64 (192+n)+18446744073709551424#64 = BitVec.ofNat 64 n := decode_short_tag_value n 192
  have cmp := @decode_word_lt n (stop-pos) (by omega) (by omega)
  have plus : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n+1) := by rw [BitVec.ofNat_add]
  have cmpNext := @decode_word_lt (n+1) (stop-pos) (by omega) (by omega)
  have single : BitVec.ofNat 64 n = 1#64 ↔ n = 1 := @decode_word_eq n 1 (by omega) (by decide)
  have start : BitVec.ofNat 64 (pos+1) = BitVec.ofNat 64 pos + 1#64 := by rw [BitVec.ofNat_add]
  have endAt : BitVec.ofNat 64 (pos+1+n) = BitVec.ofNat 64 pos + (1#64+BitVec.ofNat 64 n) := by
    rw [BitVec.ofNat_add,start,BitVec.add_assoc]
  by_cases full : stop-pos ≤ n
  · have no : ¬n < stop-pos := by omega
    cases k <;> finish_short
  have enough : n < stop-pos := by omega
  have room : ¬stop ≤ n+pos := by omega
  have classify (live : n = 1) :
      ((s.mem.read8 (source+(BitVec.ofNat 64 pos + 1#64))).zeroExtend 64).ult 128#64 =
        decide (input[pos+1]! < 0x80) := by
    have inside : pos+1 < input.size := by omega
    rw [← start,decode_wire_byte _ inside wire,getElem!_pos input _ inside,decode_byte_low_test]
  cases root with
  | false =>
    have z : s.reg 7#5 = 0#64 := by by_contra nz; exact Bool.false_ne_true (top.mp nz)
    cases k with
    | list => finish_short
    | bytes =>
      by_cases one : n = 1
      · have check := classify one
        subst n
        by_cases low : input[pos+1]! < 0x80 <;> finish_short
      · finish_short
  | true =>
    have nz := top.mpr rfl
    by_cases trailing : n+1 < stop-pos
    · cases k <;> finish_short
    cases k with
    | list => finish_short
    | bytes =>
      by_cases one : n = 1
      · have check := classify one
        subst n
        by_cases low : input[pos+1]! < 0x80 <;> finish_short
      · finish_short

end Rlp.RISCV64
