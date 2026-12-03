import RlpProofs.RISCV64.DecodeLongStartEffects
import RlpProofs.RISCV64.DecodeHeaderState
import RlpReference.Layout

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Branch Reg)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def decodeLongEntry (k : Kind) := if k = .bytes then DecodePart.longBytes else .longList

theorem decode_long_open {s : CPU} {base : Addr} {pos stop w : Nat} (here : pos < stop)
    (max : stop < 2^64) (width : w ≤ 8) (k : Kind)
    (pc : s.pc = decodeAt base (if k = .bytes then 0x98 else 0xc2))
    (remaining : s.reg 28#5 = BitVec.ofNat 64 (stop-pos))
    (tag : s.reg 29#5 = BitVec.ofNat 64 ((if k = .bytes then 183 else 247)+w)) :
    let path := [decodeLongEntry k,.widthGuard]
    let t := decodeWalk s path
    DecodeWalkReady base s path ∧
      t.pc = decodeAt base (if pos+1+w ≤ stop then 0xcc else 0x1be) ∧
      t.reg 31#5 = BitVec.ofNat 64 w ∧ t.reg 11#5 = (if k = .bytes then 1#64 else 2#64) ∧
      t.mem = s.mem ∧ ∀ r : Reg, r ≠ 11#5 → r ≠ 31#5 → t.reg r = s.reg r := by
  have add (n : Nat) : BitVec.ofNat 64 (n+w) + (-BitVec.ofNat 64 n) = BitVec.ofNat 64 w := by
    rw [Nat.add_comm,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_right_neg,BitVec.add_zero]
  have sub183 := add 183
  have sub247 := add 247
  have cmp := @decode_word_lt w (stop-pos) (by omega) (by omega)
  have eq : w < stop-pos ↔ pos+1+w ≤ stop := by omega
  cases k <;> by_cases fit : pos+1+w ≤ stop <;>
    simp [*,decodeWalk,DecodeWalkReady,decodeLongEntry,DecodePart.after_mem,DecodePart.after_pc,
      DecodePart.after_reg,DecodePart.summary,DecodePart.offset,decodeRegister,decodeAt,Branch.taken,
      BitVec.add_assoc] <;> intros <;> simp_all

theorem decode_long_first_digit {s : CPU} {base source : Addr} {input : ByteArray} {pos : Nat}
    (inside : pos+1 < input.size) (pc : s.pc = decodeAt base 0xcc)
    (data : s.reg 12#5 = source) (index : s.reg 17#5 = BitVec.ofNat 64 pos)
    (wire : BytesAt s.mem.read8 source 0 input) :
    let t := DecodePart.leadingLengthByte.after s
    t.pc = decodeAt base (if input[pos+1]! = 0 then 0x1ca else 0xda) ∧
      t.reg 10#5 = source+BitVec.ofNat 64 (pos+1) ∧ t.mem = s.mem ∧
      ∀ r : Reg, r ≠ 10#5 → r ≠ 30#5 → t.reg r = s.reg r := by
  have adv : BitVec.ofNat 64 pos+1#64 = BitVec.ofNat 64 (pos+1) := by rw [BitVec.ofNat_add]
  have raw : s.mem.read8 (source+BitVec.ofNat 64 (pos+1)) = input[pos+1].toBitVec := by
    simpa using wire ⟨pos+1,inside⟩
  have zero : input[pos+1].toBitVec.zeroExtend 64 = 0#64 ↔ input[pos+1] = 0 := by
    constructor
    · intro h
      apply UInt8.toBitVec_inj.mp
      have e := congrArg (BitVec.setWidth 8) h
      simpa using e
    · intro h; rw [h]; rfl
  by_cases z : input[pos+1] = 0 <;>
    simp [*,DecodePart.after_pc,DecodePart.after_mem,DecodePart.after_reg,DecodePart.summary,decodeRegister,
      decodeAt,Branch.taken,getElem!_pos input (pos+1) inside,BitVec.add_assoc] <;> intros <;> simp_all

theorem decode_length_start {s : CPU} {base source : Addr} (pos w : Nat) (pc : s.pc = decodeAt base 0xda)
    (beginPtr : s.reg 10#5 = source+BitVec.ofNat 64 (pos+1)) (width : s.reg 31#5 = BitVec.ofNat 64 w) :
    let t := DecodePart.lengthStart.after s
    t.pc = decodeAt base 0xe0 ∧ t.reg 29#5 = source+BitVec.ofNat 64 (pos+1+w) ∧
      t.reg 30#5 = 0#64 ∧ t.mem = s.mem ∧ ∀ r : Reg, r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r := by
  simp [*,DecodePart.after_pc,DecodePart.after_mem,DecodePart.after_reg,DecodePart.summary,decodeRegister,
    decodeAt,BitVec.ofNat_add,BitVec.add_assoc] <;> intros <;> simp_all

end Rlp.RISCV64
