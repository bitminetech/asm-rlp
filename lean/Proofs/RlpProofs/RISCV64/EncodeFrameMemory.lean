import RlpProofs.RISCV64.EncodeFrameEnterEffect
import RlpProofs.RISCV64.EncodeSizeStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell)
open Rlp.Baseline (Placement)
open Rlp.Layout

private def SavedSlot := Reg × Addr

private def separated (left right : SavedSlot) : Prop :=
  left.2.toNat + 8 ≤ right.2.toNat ∨ right.2.toNat + 8 ≤ left.2.toNat

private theorem slot_gap (base : Addr) (offset other lane : Nat)
    (inside : lane < 8) (left : offset < 48) (right : other < 48)
    (gap : offset + 8 ≤ other ∨ other + 8 ≤ offset) :
    8 ≤ ((base + BitVec.ofNat 64 (offset + lane)) - (base + BitVec.ofNat 64 other)).toNat := by
  by_contra overlap
  let i := ((base + BitVec.ofNat 64 (offset + lane)) - (base + BitVec.ofNat 64 other)).toNat
  have small : i < 8 := by omega
  have addr : base + BitVec.ofNat 64 (offset + lane) = base + BitVec.ofNat 64 (other + i) := by
    have sum : base + BitVec.ofNat 64 (other + i) = (base + BitVec.ofNat 64 other) + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum]
    change base + BitVec.ofNat 64 (offset + lane) =
      (base + BitVec.ofNat 64 other) +
        BitVec.ofNat 64 ((base + BitVec.ofNat 64 (offset + lane)) -
          (base + BitVec.ofNat 64 other)).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (base + BitVec.ofNat 64 other),
      BitVec.sub_add_cancel]
  have numeric := congrArg (fun a => (a - base).toNat) addr
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offset + lane < 2^64 by omega),
    Nat.mod_eq_of_lt (show other + i < 2^64 by omega)] at numeric
  omega

theorem encoder_small_word_slots (base : Addr) (offset other lane : Nat)
    (inside : lane < 8) (left : offset < 48) (right : other < 48)
    (gap : offset + 8 ≤ other ∨ other + 8 ≤ offset) :
    8 ≤ ((base + BitVec.ofNat 64 (offset + lane)) - (base + BitVec.ofNat 64 other)).toNat :=
  slot_gap base offset other lane inside left right gap

private theorem saved_slot_bound (slot : SavedSlot) (inside : slot ∈ encodeSavedSlots) :
    slot.2.toNat + 8 ≤ 48 := by
  have checked : encodeSavedSlots.all (fun x => decide (x.2.toNat + 8 ≤ 48)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked slot inside)

private theorem push_saved (s : CPU) (base : Addr) (slots : List SavedSlot)
    (bounded : ∀ slot ∈ slots, slot.2.toNat < 48) (layout : slots.Pairwise separated)
    (m : Arm64.Memory) :
    ∀ slot ∈ slots, WordAt (slots.foldl (fun mem p => mem.write64 (base + p.2) (s.reg p.1)) m).read8
      base slot.2.toNat (s.reg slot.1).toNat := by
  induction slots generalizing m with
  | nil =>
    intro slot empty
    cases empty
  | cons head slots ih =>
    obtain ⟨gaps, distinct⟩ := List.pairwise_cons.mp layout
    intro slot inSlots
    rcases List.mem_cons.mp inSlots with same | later
    · subst slot
      let updated := m.write64 (base + head.2) (s.reg head.1)
      have word : WordAt updated.read8 base head.2.toNat (s.reg head.1).toNat := by
        simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
          write_word_at m base head.2.toNat (s.reg head.1).toNat (s.reg head.1).isLt
      refine ⟨word.1, ?_⟩
      intro k
      let byteAddr := base + BitVec.ofNat 64 (head.2.toNat + k.val)
      have stable : ∀ (rest : List SavedSlot) (mem : Arm64.Memory), rest ⊆ slots →
          (rest.foldl (fun m p => m.write64 (base + p.2) (s.reg p.1)) mem).cells byteAddr = mem.cells byteAddr := by
        intro rest
        induction rest with
        | nil => intro mem _; rfl
        | cons step rest ih =>
          intro mem inside
          have stepIn := inside List.mem_cons_self
          have room : 8 ≤ (byteAddr - (base + step.2)).toNat := by
            have distance := slot_gap base head.2.toNat step.2.toNat k.val k.isLt
              (bounded head List.mem_cons_self) (bounded step (List.mem_cons_of_mem _ stepIn)) (gaps step stepIn)
            simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using distance
          exact (ih _ (fun {_} seen => inside (List.mem_cons_of_mem _ seen))).trans
            (write64_cells_outside _ _ _ _ room)
      exact (read8_of_cell byteAddr (stable slots updated (fun {_} here => here))).trans (word.2 k)
    · exact ih (fun q inTail => bounded q (List.mem_cons_of_mem _ inTail)) distinct
        (m.write64 (base + head.2) (s.reg head.1)) slot later

theorem encode_frame_saved_words (s : CPU) (slot : Reg × Addr) (saved : slot ∈ encodeSavedSlots) :
    (encodeFrameMemory s).read64 (s.reg 2#5 - 48#64 + slot.2) = s.reg slot.1 := by
  have all : encodeSavedSlots.Pairwise separated := by
    change List.Pairwise (fun left right : SavedSlot =>
      left.2.toNat + 8 ≤ right.2.toNat ∨ right.2.toNat + 8 ≤ left.2.toNat) encodeSavedSlots
    decide +kernel
  have word := push_saved s (s.reg 2#5 - 48#64) encodeSavedSlots
    (fun slot inside => by have := saved_slot_bound slot inside; omega) all s.mem slot saved
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using read_word_at word

theorem encode_frame_memory_outside (s : CPU) {stack : Region}
    (valid : stack.Valid) (enough : stack.bytes = 48) (base : s.reg 2#5 - 48#64 = stack.base) :
    ∀ addr, ¬stack.Contains addr → (encodeFrameMemory s).cells addr = s.mem.cells addr := by
  intro addr outside
  unfold encodeFrameMemory
  rw [base]
  generalize baseRows : encodeSavedSlots = slots
  have member : slots ⊆ encodeSavedSlots := by rw [baseRows]; exact fun {_} found => found
  clear baseRows
  generalize initialMem : s.mem = mem
  clear initialMem
  induction slots generalizing mem with
  | nil => rfl
  | cons head slots ih =>
    have off : head.2.toNat + 8 ≤ stack.bytes := by
      rw [enough]
      exact saved_slot_bound head (member List.mem_cons_self)
    have distance : 8 ≤ (addr - (stack.base + head.2)).toNat := by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using slot_byte_outside valid off outside
    exact (ih (fun {_} seen => member (List.mem_cons_of_mem _ seen)) _).trans
      (write64_cells_outside _ _ _ _ distance)

#print axioms encode_frame_saved_words
#print axioms encode_frame_memory_outside

end Rlp.RISCV64
