import RlpProofs.RISCV64.DecodeLongEndEffects
import RlpProofs.RISCV64.DecodeHeaderState

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Branch)
open Rlp.Reference

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

local macro "finish_long_end" : tactic =>
  `(tactic| simp [*,decodeLongEndParts,decodeWalk,DecodeWalkReady,DecodePart.after_pc,DecodePart.after_reg,
    DecodePart.summary,DecodePart.offset,DecodeHeadAt,DecodeHeaderExit,DecodeExit.offset,
    decodeRegister,Branch.taken,decodeAt,BitVec.add_assoc])

theorem decode_long_end {base : Addr} {s : CPU} {pos stop width n : Nat}
    (room : pos+1+width ≤ stop) (size : stop < 2^64) (fits : n < 2^64)
    (k : Kind) (root : Bool) (pc : s.pc = decodeAt base 0xf0)
    (cursor : s.reg 17#5 = BitVec.ofNat 64 pos) (remain : s.reg 28#5 = BitVec.ofNat 64 (stop-pos))
    (w : s.reg 31#5 = BitVec.ofNat 64 width) (value : s.reg 30#5 = BitVec.ofNat 64 n)
    (mode : s.reg 11#5 = if k = .bytes then 1#64 else 2#64)
    (top : s.reg 7#5 ≠ 0#64 ↔ root = true) :
    let space := stop-(pos+1+width)
    let parts := decodeLongEndParts root k n space
    DecodeWalkReady base s parts ∧ DecodeHeadAt base (decodeWalk s parts)
      (if root = true ∧ n < 56 then .error .nonCanonical
       else if space < n then .error .truncated
       else if root = true ∧ n < space then .error .trailingBytes
       else if n < 56 then .error .nonCanonical
       else .item k (pos+1+width) n) := by
  let space := stop-(pos+1+width)
  have bounded : space < 2^64 := by dsimp [space]; omega
  have available : BitVec.ofNat 64 (stop-pos) - BitVec.ofNat 64 width + 18446744073709551615#64 = BitVec.ofNat 64 space := by
    rw [decode_remaining_word (show width ≤ stop-pos by omega)]
    rw [show (18446744073709551615#64 : Addr) = -BitVec.ofNat 64 1 by decide,
      ← BitVec.sub_eq_add_neg]
    rw [decode_remaining_word (show 1 ≤ stop-pos-width by omega)]
    congr 1; dsimp [space]; omega
  have smallTest : (BitVec.ofNat 64 n).ult 56#64 = decide (n < 56) := @decode_word_lt n 56 fits (by decide)
  have cmp := @decode_word_lt space n bounded fits
  have eqSize := @decode_word_eq n space fits bounded
  have start : BitVec.ofNat 64 (pos+1+width) = BitVec.ofNat 64 pos + (BitVec.ofNat 64 width + 1#64) := by
    rw [Nat.add_right_comm pos 1 width,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc]
  have finish : BitVec.ofNat 64 (pos+1+width+n) =
      BitVec.ofNat 64 pos + (BitVec.ofNat 64 width + (1#64 + BitVec.ofNat 64 n)) := by
    rw [BitVec.ofNat_add,start,BitVec.add_assoc,BitVec.add_assoc]
  change DecodeWalkReady base s (decodeLongEndParts root k n space) ∧
    DecodeHeadAt base (decodeWalk s (decodeLongEndParts root k n space))
      (if root = true ∧ n < 56 then .error .nonCanonical
       else if space < n then .error .truncated
       else if root = true ∧ n < space then .error .trailingBytes
       else if n < 56 then .error .nonCanonical else .item k (pos+1+width) n)
  cases root with
  | false =>
    have z : s.reg 7#5 = 0#64 := by by_contra nz; exact Bool.false_ne_true (top.mp nz)
    by_cases truncated : space < n
    · finish_long_end
    by_cases same : n = space
    · subst n; by_cases small : space < 56 <;> cases k <;> finish_long_end
    · by_cases small : n < 56 <;> cases k <;> finish_long_end
  | true =>
    have nz := top.mpr rfl
    by_cases small : n < 56
    · finish_long_end
    by_cases truncated : space < n
    · finish_long_end
    by_cases same : n = space
    · subst n
      cases k <;> finish_long_end
    · have strict : n < space := by omega
      finish_long_end

end Rlp.RISCV64
