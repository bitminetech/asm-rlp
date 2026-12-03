import RlpProofs.RISCV64.DecodeScanState

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Branch)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem decode_next_cursor {base : Addr} {s : CPU} {pos stop : Nat}
    (within : pos ≤ stop) (word : stop < 2^64) (pc : s.pc = decodeAt base 0x172)
    (cur : s.reg 17#5 = BitVec.ofNat 64 pos) (limit : s.reg 5#5 = BitVec.ofNat 64 stop) :
    let t := DecodePart.nextOrClose.after s
    t.pc = decodeAt base (if pos < stop then 0x2c else 0x176) ∧ DecodeHeaderFrame s t ∧ t.reg 7#5 = s.reg 7#5 := by
  have eq := @decode_word_eq pos stop (by omega) word
  by_cases left : pos < stop
  · have different := Nat.ne_of_lt left
    have ne : BitVec.ofNat 64 pos ≠ BitVec.ofNat 64 stop := fun h => (Nat.ne_of_lt left) (eq.mp h)
    refine ⟨?_,⟨?_,?_⟩,?_⟩ <;> simp [*,DecodePart.after_pc,DecodePart.after_reg,DecodePart.after_mem,DecodePart.summary,decodeRegister,decodeAt,BitVec.add_assoc,Branch.taken]
  · have same : pos = stop := by omega
    refine ⟨?_,⟨?_,?_⟩,?_⟩ <;> simp [*,DecodePart.after_pc,DecodePart.after_reg,DecodePart.after_mem,DecodePart.summary,decodeRegister,decodeAt,BitVec.add_assoc,Branch.taken]

theorem ScanPosition.approach {w s pos stop fs a b atTag} (h : ScanPosition w s pos stop fs a b)
    (mode : DecodeScanMode w s pos stop fs b atTag) (bound : stop ≤ w.input.size) (within : pos ≤ stop) :
    let path := if atTag then [] else [DecodePart.nextOrClose]
    let t := decodeWalk s path
    DecodeWalkReady w.base s path ∧ ScanPosition w t pos stop fs a b ∧ t.mem = s.mem ∧
      (if pos < stop then t.pc = decodeAt w.base 0x2c ∧ (t.reg 7#5 ≠ 0#64 ↔ fs.isEmpty = true)
       else t.pc = decodeAt w.base 0x176 ∧ 0 < b.size ∧ t.reg 7#5 = 0#64) := by
  cases atTag with
  | true =>
    obtain ⟨pc,lt,empty,flag⟩ := mode
    subst fs
    exact ⟨trivial,h,rfl,by simpa [lt,decodeWalk,flag] using pc⟩
  | false =>
    obtain ⟨pc,zero,positive,nested⟩ := mode
    have endWord : stop < 2^64 := lt_of_le_of_lt bound w.wireSize
    obtain ⟨tp,f,keep⟩ := decode_next_cursor within endWord pc h.cursor h.endReg
    refine ⟨⟨pc,trivial⟩,h.header f,f.memory,?_⟩
    by_cases here : pos < stop
    · have nextRoot : fs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (nested here)
      simpa [here,nextRoot,decodeWalk,keep,zero] using tp
    · simpa [here,decodeWalk,keep,zero,positive] using tp

end Rlp.RISCV64
