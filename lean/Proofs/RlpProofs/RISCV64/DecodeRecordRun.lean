import RlpProofs.RISCV64.DecodeRecordWrite

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg Branch)
open Rlp.Reference Rlp.Layout

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

structure DecodeRecordAfter (base table : Addr) (s t : CPU) (kind : Kind)
    (i start n stop parent : Nat) : Prop where
  pc : t.pc = decodeAt base 0x172
  memory : t.mem = ARM64.storeRecord s.mem table (slotOffset i) ⟨kind,start,n,if kind = .bytes then 1 else parent⟩
  count : t.reg 16#5 = BitVec.ofNat 64 (i+1)
  cursor : t.reg 17#5 = BitVec.ofNat 64 (if kind = .bytes then start+n else start)
  limit : t.reg 5#5 = BitVec.ofNat 64 (if kind = .bytes then stop else start+n)
  link : t.reg 6#5 = BitVec.ofNat 64 (if kind = .bytes then parent else i)
  root : t.reg 7#5 = 0#64
  saved : ∀ r : Reg, r ∉ [5,6,7,16,17,29,31] → t.reg r = s.reg r

theorem decode_record_stored {s : CPU} {base dest : Addr} {i cap start n stop parent : Nat}
    (kind : Kind) (fit : i < cap) (capBound : cap < 2^64)
    (beginPC : s.pc = decodeAt base (if kind = .bytes then 0x126 else 0x14a))
    (size : s.reg 15#5 = BitVec.ofNat 64 cap) (count : s.reg 16#5 = BitVec.ofNat 64 i)
    (table : s.reg 14#5 = dest+24#64) (off : s.reg 13#5 = BitVec.ofNat 64 start)
    (len : s.reg 30#5 = BitVec.ofNat 64 n) (link : s.reg 6#5 = BitVec.ofNat 64 parent)
    (current : s.reg 5#5 = BitVec.ofNat 64 stop) (next : kind = .bytes → s.reg 10#5 = BitVec.ofNat 64 (start+n)) :
    let path := decodeRecordParts kind true
    DecodeWalkReady base s path ∧ DecodeRecordAfter base dest s (decodeWalk s path) kind i start n stop parent := by
  have cmp : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 cap) = true := by
    rw [decode_word_lt (by omega) capBound]; exact decide_eq_true fit
  have slot := decode_slot_address dest i
  have slotField (f : Nat) : (BitVec.ofNat 64 i <<< 5) + (dest+(24#64+BitVec.ofNat 64 f)) =
      dest+BitVec.ofNat 64 (slotOffset i+f) := by
    rw [← BitVec.add_assoc dest,← BitVec.add_assoc,slot,BitVec.add_assoc,← BitVec.ofNat_add]
  have f8 := slotField 8
  have f16 := slotField 16
  have f24 := slotField 24
  cases kind <;>
    refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp [*,decodeRecordParts,DecodeWalkReady,decodeWalk,DecodePart.after_pc,DecodePart.after_mem,DecodePart.after_reg,
      DecodePart.summary,DecodePart.offset,decodeRegister,decodeAt,Branch.taken,ARM64.storeRecord,ARM64.putWord,
      BitVec.ofNat_add,BitVec.add_assoc] <;> intros <;> simp_all

theorem decode_record_refused {s : CPU} {base : Addr} {i cap : Nat} (kind : Kind) (full : cap ≤ i)
    (iword : i < 2^64) (cword : cap < 2^64) (pc : s.pc = decodeAt base (if kind = .bytes then 0x126 else 0x14a))
    (count : s.reg 16#5 = BitVec.ofNat 64 i) (size : s.reg 15#5 = BitVec.ofNat 64 cap) :
    let path := decodeRecordParts kind false
    let t := decodeWalk s path
    DecodeWalkReady base s path ∧ t.pc = decodeAt base 0x1ba ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have cap := decode_record_capacity kind iword cword pc count size
  have refusal : ¬i < _ := Nat.not_lt.mpr full
  cases kind <;> simpa [decodeRecordParts,decodeWalk,DecodeWalkReady,decodeAt,DecodePart.offset,pc,refusal] using cap

end Rlp.RISCV64
