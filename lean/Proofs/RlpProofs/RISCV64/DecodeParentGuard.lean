import RlpProofs.RISCV64.DecodeScanState

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg Branch)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem decode_parent_guard {s : CPU} {base : Addr} (outer empty : Bool)
    (pc : s.pc = decodeAt base (if outer then 0x190 else 0x176))
    (sentinel : s.reg 6#5 = -1#64 ↔ empty = true) :
    let p := if outer then DecodePart.outerCheck else DecodePart.parentCheck
    let t := p.after s
    t.pc = decodeAt base (if empty then 0x1a8 else if outer then 0x196 else 0x17c) ∧ DecodeHeaderFrame s t := by
  cases outer <;> cases empty <;>
    simp only [Bool.false_eq_true,iff_false,iff_true,if_true,if_false] at pc sentinel ⊢ <;>
    refine ⟨?_,⟨?_,?_⟩⟩
  all_goals try (intro r keep; have away : r ≠ 29#5 := by intro eq; subst r; exact keep (by decide))
  all_goals simp [*,DecodePart.after_pc,DecodePart.after_mem,DecodePart.after_reg,DecodePart.summary,decodeRegister,decodeAt,BitVec.add_assoc,Branch.taken] at * <;> assumption

theorem ScanPosition.parentSentinel {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) :
    s.reg 6#5 = -1#64 ↔ fs.isEmpty = true := by
  have capacity : a.size ≤ recordsThatFit w.output.bytes := h.stack.size ▸ h.space
  have natTest := h.stack.link_sentinel capacity h.frame.arena.size.2.2.2.1
  have value := @decode_word_eq (parentLink fs) (wordLimit-1) h.parentBound (by decide)
  change s.reg 6#5 = BitVec.ofNat 64 (wordLimit-1) ↔ _
  rw [h.parent,value,natTest]
  cases fs <;> simp

end Rlp.RISCV64
