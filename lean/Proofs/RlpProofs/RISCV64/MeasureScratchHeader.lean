import RlpProofs.RISCV64.MeasureReverseFrame
import Proofs.ARM64.ImportedCallerEntry

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Reference Rlp.Layout
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)

theorem scratch_header_before_slots (scratch : Region) (n : Nat)
    (valid : scratch.Valid) (capacity : scratchSize n ≤ scratch.bytes) (k : Fin 8) :
    ∀ i < n, 8 ≤ (scratch.base + BitVec.ofNat 64 k.val - cellAt scratch.base i).toNat := by
  intro i hi
  unfold Region.Valid at valid
  unfold scratchSize at capacity
  let slot := Region.mk (cellAt scratch.base i) 8
  have validOffset : 8 + 8 * i < 2^64 := by omega
  have noWrap : scratch.base.toNat + (8 + 8 * i) < 2^64 := by omega
  have slotBase : slot.base.toNat = scratch.base.toNat + (8 + 8 * i) := by
    change (cellAt scratch.base i).toNat = _
    simp only [cellAt, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt validOffset, Nat.mod_eq_of_lt noWrap]
  have inner : slot.Valid := by
    unfold Region.Valid
    rw [slotBase]
    have : slot.bytes = 8 := rfl
    omega
  have outside : ¬ slot.Contains (scratch.base + BitVec.ofNat 64 k.val) := by
    intro contains
    unfold Region.Contains at contains
    have laneSmall : k.val < 2^64 := by have := k.isLt; omega
    have laneNoWrap : scratch.base.toNat + k.val < 2^64 := by have := k.isLt; omega
    rw [slotBase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt laneSmall,
      Nat.mod_eq_of_lt laneNoWrap] at contains
    have := k.isLt
    omega
  exact caller_outside_delta slot inner _ outside

theorem scratch_header_preserved {s out : CPU} {scratch : Region} {n : Nat}
    (header : Sized s.mem.read8 scratch) (fits : scratchSize n ≤ scratch.bytes)
    (frame : ∀ q, (∀ j < n, 8 ≤ (q - cellAt scratch.base j).toNat) → out.mem.cells q = s.mem.cells q) :
    Sized out.mem.read8 scratch := by
  refine ⟨header.1, header.2.1, header.2.2.1, header.2.2.2.1, fun lane => ?_⟩
  have stay := frame (scratch.base + BitVec.ofNat 64 lane.val)
    (scratch_header_before_slots scratch n header.1 fits lane)
  simpa only [Nat.zero_add] using (read8_of_cell _ stay).trans (by simpa only [Nat.zero_add] using header.2.2.2.2 lane)

#print axioms scratch_header_preserved


theorem outside_scratch_outside_slots (scratch : Region) (n : Nat)
    (valid : scratch.Valid) (capacity : scratchSize n ≤ scratch.bytes) {q : Addr}
    (outside : ¬scratch.Contains q) :
    ∀ i < n, 8 ≤ (q - cellAt scratch.base i).toNat := by
  intro i inside
  let slot := Region.mk (cellAt scratch.base i) 8
  have capacity' := capacity
  unfold scratchSize at capacity'
  have valid' := valid
  unfold Region.Valid at valid'
  have noWrap : scratch.base.toNat + (8 + 8 * i) < 2^64 := by omega
  have offsetWord : 8 + 8 * i < 2^64 := by omega
  have exactAddr : slot.base.toNat = scratch.base.toNat + (8 + 8 * i) := by
    change (cellAt scratch.base i).toNat = _
    simp only [cellAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap, Nat.mod_eq_of_lt offsetWord]
  have legal : slot.Valid := by
    unfold Region.Valid
    rw [exactAddr]
    change scratch.base.toNat + (8 + 8 * i) + 8 ≤ 2^64
    omega
  exact caller_outside_delta slot legal _ (fun sits => outside (by
    unfold Region.Contains at sits ⊢
    rw [exactAddr] at sits
    change _ ∧ q.toNat < scratch.base.toNat + (8 + 8 * i) + 8 at sits
    omega))

#print axioms outside_scratch_outside_slots


theorem scratch_header_frame {s out : CPU} {scratch : Region} {n : Nat}
    (header : Sized s.mem.read8 scratch) (fits : scratchSize n ≤ scratch.bytes)
    (frame : ∀ q, (∀ j < n, 8 ≤ (q - cellAt scratch.base j).toNat) → out.mem.cells q = s.mem.cells q)
    {addr : Addr} (inside : (Region.mk scratch.base 8).Contains addr) :
    scratch.Contains addr ∧ out.mem.read8 addr = s.mem.read8 addr := by
  have extent := header.2.2.1
  have h : scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + 8 := inside
  have region : scratch.Contains addr := by
    unfold Region.Contains
    omega
  let lane : Fin 8 := ⟨addr.toNat - scratch.base.toNat, by omega⟩
  have equals : scratch.base + BitVec.ofNat 64 lane.val = addr := by
    apply BitVec.eq_of_toNat_eq
    have small : lane.val < 2^64 := by have := lane.isLt; omega
    have precise : scratch.base.toNat + lane.val = addr.toNat := by change scratch.base.toNat + (addr.toNat - scratch.base.toNat) = _; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, precise, Nat.mod_eq_of_lt addr.isLt]
  have outside := scratch_header_before_slots scratch n header.1 fits lane
  rw [equals] at outside
  exact ⟨region, read8_of_cell addr (frame addr outside)⟩

#print axioms scratch_header_frame

end Rlp.RISCV64
