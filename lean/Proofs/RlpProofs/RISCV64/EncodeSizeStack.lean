import RlpProofs.RISCV64.ScopedControl
import RlpProofs.MeasureWrittenRange
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside read8_of_cell)
open Rlp.Baseline (Placement Event)
open Rlp.Layout

/-- Every naturally aligned frame slot is a genuine stack borrow of the wrapper. -/
theorem stack_slot_byte (p : Placement) (valid : p.stack.Valid)
    {offset lane : Nat} (fits : offset + 8 ≤ p.stack.bytes) (byte : lane < 8) :
    p.stack.Contains (p.stack.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 lane) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset p.stack valid (offset + lane) (by omega)

theorem stack_slot_alignment (p : Placement) (valid : p.stack.Valid)
    (baseAligned : p.stack.base.toNat % 8 = 0) {off : Nat}
    (within : off + 8 ≤ p.stack.bytes) (aligned : off % 8 = 0) :
    (p.stack.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have bound : p.stack.base.toNat + p.stack.bytes ≤ 2^64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : p.stack.base.toNat + off < 2^64)]
  omega

theorem slot_byte_outside {r : Region} (valid : r.Valid) {off : Nat}
    (fits : off + 8 ≤ r.bytes) {a : Addr} (outside : ¬r.Contains a) :
    8 ≤ (a - (r.base + BitVec.ofNat 64 off)).toNat := by
  by_contra notOutside
  let lane := (a - (r.base + BitVec.ofNat 64 off)).toNat
  have small : lane < 8 := by omega
  have eq : a = r.base + BitVec.ofNat 64 (off + lane) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change a = (r.base + BitVec.ofNat 64 off) + BitVec.ofNat 64 (a - (r.base + BitVec.ofNat 64 off)).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact (BitVec.sub_add_cancel _ _).symm
  rw [eq] at outside
  exact outside (caller_region_contains_offset r valid _ (by omega))

theorem stack_write_authorized {c : Call} {p : Placement} (valid : p.stack.Valid)
    (baseAligned : p.stack.base.toNat % 8 = 0) {off : Nat}
    (within : off + 8 ≤ p.stack.bytes) (aligned : off % 8 = 0) :
    AccessAuthorized c p (.write (p.stack.base + BitVec.ofNat 64 off) .double) := by
  exact ⟨stack_slot_alignment p valid baseAligned within aligned,
    fun lane small => Or.inl (stack_slot_byte p valid within small)⟩

theorem stack_read_authorized {c : Call} {p : Placement} (valid : p.stack.Valid)
    (baseAligned : p.stack.base.toNat % 8 = 0) {off : Nat}
    (within : off + 8 ≤ p.stack.bytes) (aligned : off % 8 = 0) :
    AccessAuthorized c p (.read (p.stack.base + BitVec.ofNat 64 off) .double) := by
  refine ⟨stack_slot_alignment p valid baseAligned within aligned, ?_⟩
  intro lane small
  have holds := stack_slot_byte p valid within small
  exact ⟨⟨p.stack, List.mem_cons_of_mem _ List.mem_cons_self, holds⟩,
    Or.inr (Or.inr (Or.inl holds))⟩

theorem store_prefix_framed (s : CPU) {p : Placement} (valid : p.stack.Valid) (bytes : p.stack.bytes = 32) :
    let mem := ((s.mem.write64 p.stack.base (s.reg 1#5)).write64 (p.stack.base + 8#64) (s.reg 9#5)).write64
      (p.stack.base + 16#64) (s.reg 18#5)
    ∀ a, ¬ p.stack.Contains a → mem.cells a = s.mem.cells a := by
  intro mem a outside
  have ao16 : 8 ≤ (a - (p.stack.base + 16#64)).toNat :=
    slot_byte_outside valid (off := 16) (by omega) outside
  have ao8 : 8 ≤ (a - (p.stack.base + 8#64)).toNat :=
    slot_byte_outside valid (off := 8) (by omega) outside
  have ao0 : 8 ≤ (a - p.stack.base).toNat := by
    simpa using slot_byte_outside valid (off := 0) (by omega) outside
  exact (write64_cells_outside _ _ _ _ ao16).trans
    ((write64_cells_outside _ _ _ _ ao8).trans (write64_cells_outside _ _ _ _ ao0))

private theorem stack_slots_separated (base : Addr) (offset other lane : Nat)
    (small : lane < 8) (offsetBound : offset < 32) (otherBound : other < 32)
    (apart : offset + 8 ≤ other ∨ other + 8 ≤ offset) :
    8 ≤ ((base + BitVec.ofNat 64 (offset + lane)) - (base + BitVec.ofNat 64 other)).toNat := by
  by_contra overlap
  let k := ((base + BitVec.ofNat 64 (offset + lane)) - (base + BitVec.ofNat 64 other)).toNat
  have ksmall : k < 8 := by omega
  have same : base + BitVec.ofNat 64 (offset + lane) = base + BitVec.ofNat 64 (other + k) := by
    rw [BitVec.ofNat_add other k, ← BitVec.add_assoc]
    change base + BitVec.ofNat 64 (offset + lane) = (base + BitVec.ofNat 64 other) +
      BitVec.ofNat 64 ((base + BitVec.ofNat 64 (offset + lane)) - (base + BitVec.ofNat 64 other)).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let upper := base + BitVec.ofNat 64 other
    let lower := base + BitVec.ofNat 64 (offset + lane)
    change lower = upper + (lower - upper)
    rw [BitVec.add_comm upper (lower - upper), BitVec.sub_add_cancel]
  have two := congrArg (fun a => (a - base).toNat) same
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offset + lane < 2^64 by omega),
    Nat.mod_eq_of_lt (show other + k < 2^64 by omega)] at two
  omega

theorem saved_stack_words (s : CPU) (base : Addr) :
    let mem := ((s.mem.write64 base (s.reg 1#5)).write64 (base + 8#64) (s.reg 9#5)).write64
      (base + 16#64) (s.reg 18#5)
    mem.read64 base = s.reg 1#5 ∧ mem.read64 (base + 8#64) = s.reg 9#5 ∧
      mem.read64 (base + 16#64) = s.reg 18#5 := by
  let first := s.mem.write64 base (s.reg 1#5)
  let second := first.write64 (base + 8#64) (s.reg 9#5)
  let third := second.write64 (base + 16#64) (s.reg 18#5)
  have fstWord : WordAt first.read8 base 0 (s.reg 1#5).toNat := by
    simpa using write_word_at s.mem base 0 (s.reg 1#5).toNat (s.reg 1#5).isLt
  have sndWord : WordAt second.read8 base 8 (s.reg 9#5).toNat := by
    simpa using write_word_at first base 8 (s.reg 9#5).toNat (s.reg 9#5).isLt
  have thirdWord : WordAt third.read8 base 16 (s.reg 18#5).toNat := by
    simpa using write_word_at second base 16 (s.reg 18#5).toNat (s.reg 18#5).isLt
  have firstKept : WordAt third.read8 base 0 (s.reg 1#5).toNat := by
    refine ⟨fstWord.1, fun lane => ?_⟩
    let a := base + BitVec.ofNat 64 (0 + lane.val)
    have outside8 : 8 ≤ (a - (base + 8#64)).toNat :=
      stack_slots_separated base 0 8 lane.val lane.isLt (by decide) (by decide) (by decide)
    have outside16 : 8 ≤ (a - (base + 16#64)).toNat :=
      stack_slots_separated base 0 16 lane.val lane.isLt (by decide) (by decide) (by decide)
    have same := (write64_cells_outside second (base + 16#64) a (s.reg 18#5) outside16).trans
      (write64_cells_outside first (base + 8#64) a (s.reg 9#5) outside8)
    exact (read8_of_cell a same).trans (fstWord.2 lane)
  have secondKept : WordAt third.read8 base 8 (s.reg 9#5).toNat := by
    refine ⟨sndWord.1, fun lane => ?_⟩
    let a := base + BitVec.ofNat 64 (8 + lane.val)
    have outside16 : 8 ≤ (a - (base + 16#64)).toNat :=
      stack_slots_separated base 8 16 lane.val lane.isLt (by decide) (by decide) (by decide)
    have same := write64_cells_outside second _ a (s.reg 18#5) outside16
    exact (read8_of_cell a same).trans (sndWord.2 lane)
  exact ⟨by simpa using read_word_at firstKept, by simpa using read_word_at secondKept,
    by simpa using read_word_at thirdWord⟩

#print axioms store_prefix_framed

end Rlp.RISCV64
