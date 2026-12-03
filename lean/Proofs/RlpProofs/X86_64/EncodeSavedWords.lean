import RlpProofs.X86_64.EncodeBorrow

namespace Rlp.X86_64

open X86 Rlp.Baseline Rlp.Layout

def encoderSavedWords (base : Val) (before : Cpu) : List (Nat × Val) :=
  [(8, before.regs.get .rbx), (16, before.regs.get .rbp), (24, before.regs.get .r12),
   (32, before.regs.get .r13), (40, before.regs.get .r14), (48, before.regs.get .r15),
   (64, base + 0x3bf)]

def Mem.saveWords (sp : Val) (mem : Mem) (words : List (Nat × Val)) : Mem :=
  words.foldl (fun curr row => curr.writeSize .q (sp - BitVec.ofNat 64 row.1) row.2) mem

private theorem stack_lanes_disjoint (sp : Val) {left right i j : Nat}
    (hl : left ≤ 64) (hr : right ≤ 64) (hi : i < 8) (hj : j < 8)
    (gap : left + 8 ≤ right ∨ right + 8 ≤ left) :
    sp - BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      sp - BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  intro eq
  have shifted := congrArg (fun v : Val => v + BitVec.ofNat 64 (left + right) - sp) eq
  simp only [BitVec.ofNat_add, BitVec.sub_eq_add_neg] at shifted
  rw [show sp + -BitVec.ofNat 64 left + BitVec.ofNat 64 i +
      (BitVec.ofNat 64 left + BitVec.ofNat 64 right) + -sp =
        (sp + -sp) + (BitVec.ofNat 64 left + -BitVec.ofNat 64 left) +
          (BitVec.ofNat 64 i + BitVec.ofNat 64 right) by ac_rfl,
    show sp + -BitVec.ofNat 64 right + BitVec.ofNat 64 j +
      (BitVec.ofNat 64 left + BitVec.ofNat 64 right) + -sp =
        (sp + -sp) + (BitVec.ofNat 64 right + -BitVec.ofNat 64 right) +
          (BitVec.ofNat 64 j + BitVec.ofNat 64 left) by ac_rfl] at shifted
  have normal : BitVec.ofNat 64 (i + right) = BitVec.ofNat 64 (j + left) := by
    simpa only [BitVec.add_right_neg, BitVec.zero_add, BitVec.ofNat_add] using shifted
  have counts := congrArg BitVec.toNat normal
  simp only [BitVec.toNat_ofNat] at counts
  rw [Nat.mod_eq_of_lt (by omega : i + right < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j + left < 2 ^ 64)] at counts
  omega

private theorem other_saved_word (mem : Mem) (sp value : Val) {left right : Nat}
    (hl : left ≤ 64) (hr : right ≤ 64) (gap : left + 8 ≤ right ∨ right + 8 ≤ left) :
    (mem.writeSize .q (sp - BitVec.ofNat 64 left) value).readSize .q
        (sp - BitVec.ofNat 64 right) = mem.readSize .q (sp - BitVec.ofNat 64 right) := by
  apply Mem.readN_congr
  intro j hj
  apply writeN_frame
  intro i hi
  exact stack_lanes_disjoint sp hl hr hi hj gap

private theorem saveWords_preserve (sp : Val) (mem : Mem) {words : List (Nat × Val)} {off : Nat}
    (bounded : off ≤ 64)
    (away : ∀ row ∈ words, row.1 ≤ 64 ∧ (row.1 + 8 ≤ off ∨ off + 8 ≤ row.1)) :
    (Mem.saveWords sp mem words).readSize .q (sp - BitVec.ofNat 64 off) =
      mem.readSize .q (sp - BitVec.ofNat 64 off) := by
  induction words generalizing mem with
  | nil => rfl
  | cons row later ih =>
    have apart := away row List.mem_cons_self
    change (Mem.saveWords sp (mem.writeSize .q (sp - BitVec.ofNat 64 row.1) row.2) later).readSize .q _ = _
    rw [ih _ (fun r member => away r (.tail _ member))]
    exact other_saved_word _ sp row.2 apart.1 bounded apart.2

private theorem written_saved_word (sp : Val) (mem : Mem) {words : List (Nat × Val)}
    {off : Nat} {value : Val} (member : (off, value) ∈ words)
    (bounded : off ≤ 64)
    (apart : ∀ row ∈ words, row = (off, value) ∨
      row.1 ≤ 64 ∧ (row.1 + 8 ≤ off ∨ off + 8 ≤ row.1))
    (distinct : (words.map Prod.fst).Nodup) :
    (Mem.saveWords sp mem words).readSize .q (sp - BitVec.ofNat 64 off) = value := by
  induction words generalizing mem with
  | nil => contradiction
  | cons row later ih =>
    change (Mem.saveWords sp (mem.writeSize .q (sp - BitVec.ofNat 64 row.1) row.2) later).readSize .q _ = _
    have nodup := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with here | rest
    · subst row
      rw [saveWords_preserve _ _ bounded (fun r rm => by
        rcases apart r (.tail _ rm) with eq | other
        · exfalso
          exact nodup.1 (List.mem_map.mpr ⟨r, rm, congrArg Prod.fst eq⟩)
        · exact other)]
      exact readSize_writeSize_q _ _ _
    · exact ih _ rest (fun r rm => apart r (.tail _ rm)) nodup.2

theorem encode_ready_saved_map (base : Val) (before : Cpu) :
    (encodeMeasureReady base before).mem =
      Mem.saveWords (before.regs.get .rsp) before.mem (encoderSavedWords base before) := by
  change ((encodePushSix base before).mem.writeSize .q (before.regs.get .rsp - 64) (base + 0x3bf)) = _
  simp [encodePushSix, encodePushFive, encodePushFour, encodePushThree, encodePushTwo, encodePushOne,
    pushed, Regs.get_set_same, Regs.get_set_ne, Mem.saveWords, encoderSavedWords, BitVec.sub_sub]

theorem encoder_ready_saved_reg (base : Val) (before : Cpu)
    {reg : GPR} {off : Nat}
    (slot : (reg, off) ∈ [(.rbx, 8), (.rbp, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48)]) :
    (encodeMeasureReady base before).mem.readSize .q (before.regs.get .rsp - BitVec.ofNat 64 off) =
      before.regs.get reg := by
  rw [encode_ready_saved_map]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at slot
  rcases slot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    apply written_saved_word _ _ (by simp [encoderSavedWords]) (by decide) _ (by simp only [encoderSavedWords, List.map_cons, List.map_nil, Prod.fst]; decide +kernel) <;>
    intro row present <;>
    simp only [encoderSavedWords, List.mem_cons, List.not_mem_nil, or_false] at present <;>
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (by simp only [Prod.fst]; omega)

theorem encoder_ready_caller_link (base : Val) (before : Cpu) :
    (encodeMeasureReady base before).mem.readSize .q (before.regs.get .rsp) =
      before.mem.readSize .q (before.regs.get .rsp) := by
  rw [encode_ready_saved_map]
  have same := saveWords_preserve (before.regs.get .rsp) before.mem (words := encoderSavedWords base before)
    (off := 0) (by decide) (by
      intro row present
      simp only [encoderSavedWords, List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst] <;> omega)
  have zero : before.regs.get .rsp - BitVec.ofNat 64 0 = before.regs.get .rsp := BitVec.sub_zero _
  rwa [zero] at same

end Rlp.X86_64
