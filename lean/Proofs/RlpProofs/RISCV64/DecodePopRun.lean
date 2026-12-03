import RlpProofs.RISCV64.DecodeScanState
import RlpProofs.RISCV64.DecodeHeaderState
import RlpProofs.ARM64.DecodePublish

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg Branch)
open Rlp.Reference Rlp.Layout

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem decode_slot_field (dest : Addr) (i f : Nat) :
    ((BitVec.ofNat 64 i <<< 5)+(dest+24#64))+BitVec.ofNat 64 f =
      dest+BitVec.ofNat 64 (slotOffset i+f) := by
  rw [decode_slot_address,BitVec.ofNat_add,BitVec.add_assoc]

theorem decode_close_row {s : CPU} {base dest : Addr} {i n parent : Nat} (inside : i < n)
    (pc : s.pc = decodeAt base 0x17c) (table : s.reg 14#5 = dest+24#64)
    (link : s.reg 6#5 = BitVec.ofNat 64 i) (count : s.reg 16#5 = BitVec.ofNat 64 n)
    (backlink : WordAt s.mem.read8 dest (slotOffset i+24) parent) :
    let parts := [DecodePart.loadParent,.closeParent]
    let t := decodeWalk s parts
    DecodeWalkReady base s parts ∧ t.pc = decodeAt base 0x190 ∧
      t.mem = ARM64.putWord s.mem dest (slotOffset i+24) (n - i) ∧
      t.reg 6#5 = BitVec.ofNat 64 parent ∧ ∀ r : Reg, r ∉ [6,29,30,31] → t.reg r = s.reg r := by
  have read := read_word_at backlink
  have field := decode_slot_field dest i 24
  have value := decode_remaining_word (Nat.le_of_lt inside)
  simp only [BitVec.ofNat_eq_ofNat] at field
  have atLink := (congrArg s.mem.read64 field).trans read
  simp only [BitVec.add_assoc] at atLink field
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [*,DecodeWalkReady,decodeWalk,DecodePart.after_pc,DecodePart.after_reg,DecodePart.after_mem,
      DecodePart.offset,DecodePart.summary,decodeRegister,decodeAt,ARM64.putWord,BitVec.add_assoc] <;> intros <;> try simp_all

theorem decode_restore_end {s : CPU} {base dest : Addr} {i start n : Nat} (pc : s.pc = decodeAt base 0x196)
    (table : s.reg 14#5 = dest+24#64) (link : s.reg 6#5 = BitVec.ofNat 64 i)
    (off : WordAt s.mem.read8 dest (slotOffset i+8) start) (len : WordAt s.mem.read8 dest (slotOffset i+16) n) :
    let t := DecodePart.restoreParent.after s
    t.pc = decodeAt base 0x172 ∧ t.mem = s.mem ∧ t.reg 5#5 = BitVec.ofNat 64 (start+n) ∧
      ∀ r : Reg, r ∉ [5,29,30] → t.reg r = s.reg r := by
  have f8 := decode_slot_field dest i 8
  have f16 := decode_slot_field dest i 16
  have a := read_word_at off
  have b := read_word_at len
  simp only [BitVec.ofNat_eq_ofNat] at f8 f16
  have atOff := (congrArg s.mem.read64 f8).trans a
  have atLen := (congrArg s.mem.read64 f16).trans b
  simp only [BitVec.add_assoc] at atOff atLen
  simp only [BitVec.ofNat_add,BitVec.ofNat_eq_ofNat] at a b
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [*,DecodePart.after_pc,DecodePart.after_reg,DecodePart.after_mem,DecodePart.summary,decodeRegister,
      decodeAt,BitVec.ofNat_add,BitVec.add_assoc] <;> intros <;> try simp_all

theorem decode_publish_rows {s : CPU} {base dest : Addr} {n : Nat} (pc : s.pc = decodeAt base 0x1a8)
    (table : s.reg 14#5 = dest+24#64) (count : s.reg 16#5 = BitVec.ofNat 64 n) :
    let t := DecodePart.publish.after s
    t.pc = decodeAt base 0x1b2 ∧ t.mem = (ARM64.DecodeWrite.publish n).apply dest s.mem := by
  simp [*,DecodePart.after_pc,DecodePart.after_mem,DecodePart.summary,decodeAt,ARM64.DecodeWrite.apply,ARM64.putWord,BitVec.add_assoc]

end Rlp.RISCV64
