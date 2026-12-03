import RlpProofs.RISCV64.EncodeFrameEnterEffect

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64

private def restoreSlot (s : CPU) (slot : Reg × Addr) : CPU :=
  (s.advance 2).put slot.1 (s.mem.read64 (s.reg 2 + slot.2))

private def popFrame (s : CPU) : CPU :=
  let restored := encodeSavedSlots.foldl restoreSlot s
  (restored.advance 2).put 2 (restored.reg 2 + 48)

private theorem exit_as (s : CPU) :
    applySites s encodeFrameExit = {(popFrame s) with pc := (popFrame s).reg 1 &&& ~~~(1#64)} := rfl

private theorem kept_by_load (s : CPU) (slot : Reg × Addr) (r : Reg) (different : r ≠ slot.1) :
    (restoreSlot s slot).reg r = s.reg r := by
  by_cases zero : r = 0
  · simp only [zero, reg_zero]
  · simp only [restoreSlot, reg_put, if_neg zero, if_neg different, reg_advance]

private theorem mem_after_loads (s : CPU) (slots : List (Reg × Addr)) :
    (slots.foldl restoreSlot s).mem = s.mem := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot slots ih =>
    exact (ih (restoreSlot s slot)).trans rfl

private theorem reg_after_loads (s : CPU) (slots : List (Reg × Addr)) (r : Reg)
    (kept : ∀ slot ∈ slots, r ≠ slot.1) : (slots.foldl restoreSlot s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot slots ih =>
    exact (ih (restoreSlot s slot) (fun q seen => kept q (List.mem_cons_of_mem _ seen))).trans
      (kept_by_load s slot r (kept slot List.mem_cons_self))

private theorem loaded_slot (s : CPU) (slot : Reg × Addr) (nonzero : slot.1 ≠ 0) :
    (restoreSlot s slot).reg slot.1 = s.mem.read64 (s.reg 2 + slot.2) := by
  simp only [restoreSlot, reg_put, if_neg nonzero, if_true]

private theorem restored_words (s : CPU) (slots : List (Reg × Addr))
    (nonzero : ∀ slot ∈ slots, slot.1 ≠ 0) (fixedSP : ∀ slot ∈ slots, slot.1 ≠ 2)
    (distinct : slots.Pairwise (fun left right => left.1 ≠ right.1)) :
    ∀ slot ∈ slots, (slots.foldl restoreSlot s).reg slot.1 = s.mem.read64 (s.reg 2 + slot.2) := by
  induction slots generalizing s with
  | nil =>
    intro slot absent
    cases absent
  | cons head slots ih =>
    obtain ⟨other, tailDistinct⟩ := List.pairwise_cons.mp distinct
    intro slot member
    rcases List.mem_cons.mp member with eq | after
    · subst slot
      exact (reg_after_loads (restoreSlot s head) slots head.1 other).trans
        (loaded_slot s head (nonzero head List.mem_cons_self))
    · have tail := ih (restoreSlot s head)
        (fun r seen => nonzero r (List.mem_cons_of_mem _ seen))
        (fun r seen => fixedSP r (List.mem_cons_of_mem _ seen)) tailDistinct slot after
      change (slots.foldl restoreSlot (restoreSlot s head)).reg slot.1 = _
      rw [tail]
      have hSP : (restoreSlot s head).reg 2 = s.reg 2 :=
        kept_by_load s head 2 (Ne.symm (fixedSP head List.mem_cons_self))
      have memory : (restoreSlot s head).mem = s.mem := rfl
      rw [hSP, memory]

private theorem saved_not_zero (slot : Reg × Addr) (inFrame : slot ∈ encodeSavedSlots) :
    slot.1 ≠ 0 := by
  have all : encodeSavedSlots.all (fun slot => decide (slot.1 ≠ 0)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all slot inFrame)

private theorem saved_not_sp (slot : Reg × Addr) (inFrame : slot ∈ encodeSavedSlots) :
    slot.1 ≠ 2 := by
  have all : encodeSavedSlots.all (fun slot => decide (slot.1 ≠ 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all slot inFrame)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 850000 in
theorem encode_frame_exit_effect (s : CPU) :
    let out := applySites s encodeFrameExit
    out.pc = s.mem.read64 (s.reg 2#5) &&& ~~~(1#64) ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 + 48#64 ∧
      (∀ slot ∈ encodeSavedSlots, out.reg slot.1 = s.mem.read64 (s.reg 2#5 + slot.2)) ∧
      (∀ r, r ≠ 2#5 → (∀ slot ∈ encodeSavedSlots, r ≠ slot.1) → out.reg r = s.reg r) := by
  let restored := encodeSavedSlots.foldl restoreSlot s
  have mmap : restored.mem = s.mem := mem_after_loads s _
  have sp : restored.reg 2#5 = s.reg 2#5 :=
    reg_after_loads s _ _ (fun slot seen => Ne.symm (saved_not_sp slot seen))
  have saved := restored_words s encodeSavedSlots saved_not_zero saved_not_sp (by decide)
  have afterPop (r : Reg) (apart : r ≠ 2#5) : (popFrame s).reg r = restored.reg r := by
    change ((restored.advance 2).put 2 (restored.reg 2 + 48)).reg r = _
    by_cases zero : r = 0
    · simp only [zero, reg_zero]
    · have nonStack : r ≠ (2 : Reg) := apart
      simp only [reg_put, if_neg zero, if_neg nonStack, reg_advance]
  have link : (popFrame s).reg 1#5 = s.mem.read64 (s.reg 2#5) := by
    have fetched : restored.reg 1#5 = s.mem.read64 (s.reg 2#5) := by
      simpa only [BitVec.add_zero] using saved (1#5,0#64) (by decide)
    exact (afterPop _ (by decide)).trans fetched
  have memPop : (popFrame s).mem = s.mem := mmap
  have spPop : (popFrame s).reg 2#5 = s.reg 2#5 + 48#64 := by
    change ((restored.advance 2).put 2 (restored.reg 2 + 48)).reg 2#5 = _
    simp only [reg_put, if_neg (show 2#5 ≠ 0 by decide), if_true]
    exact congrArg (· + 48#64) sp
  have restoredPop (slot : Reg × Addr) (member : slot ∈ encodeSavedSlots) :
      (popFrame s).reg slot.1 = s.mem.read64 (s.reg 2#5 + slot.2) :=
    (afterPop _ (saved_not_sp slot member)).trans (saved slot member)
  have unchangedPop (r : Reg) (apart : r ≠ 2#5) (outside : ∀ slot ∈ encodeSavedSlots, r ≠ slot.1) :
      (popFrame s).reg r = s.reg r :=
    (afterPop r apart).trans (reg_after_loads s _ r outside)
  simp only [exit_as]
  exact ⟨congrArg (· &&& ~~~(1#64)) link, memPop, spPop, restoredPop, unchangedPop⟩

#print axioms encode_frame_exit_effect

end Rlp.RISCV64
