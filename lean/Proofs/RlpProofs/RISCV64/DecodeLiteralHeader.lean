import RlpProofs.RISCV64.DecodeLiteralEffects
import RlpProofs.RISCV64.DecodeHeaderState

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Branch)
open Rlp.Reference

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem decode_literal_header {base : Addr} {s : CPU} {pos stop : Nat} (here : pos < stop)
    (bound : stop < 2^64) (root : Bool) (pc : s.pc = decodeAt base 0x40)
    (cursor : s.reg 17#5 = BitVec.ofNat 64 pos) (remaining : s.reg 28#5 = BitVec.ofNat 64 (stop-pos))
    (top : s.reg 7#5 ≠ 0#64 ↔ root = true) :
    let parts := decodeLiteralParts pos stop root
    DecodeWalkReady base s parts ∧ DecodeHeadAt base (decodeWalk s parts)
      (if root && pos+1 != stop then .error .negativeLength else .item .bytes pos 1) := by
  have finish : BitVec.ofNat 64 (pos+1) = BitVec.ofNat 64 pos + 1#64 := by rw [BitVec.ofNat_add]
  have extent : BitVec.ofNat 64 (stop-pos) = 1#64 ↔ pos+1 = stop := by
    change BitVec.ofNat 64 (stop-pos) = BitVec.ofNat 64 1 ↔ _
    rw [decode_word_eq (by omega) (by decide)]
    omega
  cases root
  · have z : s.reg 7#5 = 0#64 := by by_contra nz; exact Bool.false_ne_true (top.mp nz)
    simp [decodeLiteralParts,decodeWalk,DecodeWalkReady,DecodePart.after_pc,DecodePart.after_reg,
      DecodePart.summary,DecodePart.offset,DecodeHeadAt,decodeRegister,Branch.taken,decodeAt,pc,z,cursor,
      finish,BitVec.add_assoc]
  · have nz := top.mpr rfl
    by_cases atEnd : pos+1 = stop
    · have one := extent.mpr atEnd
      simp [decodeLiteralParts,decodeWalk,DecodeWalkReady,DecodePart.after_pc,DecodePart.after_reg,
        DecodePart.summary,DecodePart.offset,DecodeHeadAt,decodeRegister,Branch.taken,pc,decodeAt,atEnd,nz,
        cursor,remaining,one,finish,BitVec.add_assoc]
      rw [← finish,atEnd]
    · have many := mt extent.mp atEnd
      simp [decodeLiteralParts,decodeWalk,DecodeWalkReady,DecodePart.after_pc,DecodePart.after_reg,
        DecodePart.summary,DecodePart.offset,DecodeHeadAt,DecodeHeaderExit,DecodeExit.offset,decodeRegister,
        Branch.taken,pc,decodeAt,atEnd,nz,remaining,many,BitVec.add_assoc]

/-- The literal block has no data accesses, and its fall-through emits the
input byte at its original cursor. -/
theorem decode_literal_parts_header (pos stop : Nat) (root : Bool) :
    ∀ part ∈ decodeLiteralParts pos stop root, part.isHeader = true := by
  cases root <;> by_cases hit : pos+1 = stop <;>
    simp [decodeLiteralParts,hit] <;> decide

end Rlp.RISCV64
