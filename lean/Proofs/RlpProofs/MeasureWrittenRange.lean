import RlpProofs.PublicSizing
import RlpProofs.Baseline

namespace Rlp.Layout

open Rlp.Reference
open Rlp.Baseline (Event)
open Crypto.Baseline (Region Address)

def measureStoreCutoff (records : Array Record) (data : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => if wordLimit ≤ subtreeLength records data n then n + 1
    else measureStoreCutoff records data n

def writtenSlotRange (scratch : Address) (start stop : Nat) (addr : Address) : Prop :=
  ∃ i, start ≤ i ∧ i < stop ∧ ∃ lane, lane < 8 ∧
    addr = scratch + BitVec.ofNat 64 (8 + 8 * i + lane)

theorem cutoff_public {records : Array Record} {left right : ByteArray}
    (same : SameEncodingShape records left right) (n : Nat) :
    measureStoreCutoff records left n = measureStoreCutoff records right n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have reflected : subtreeLength records left n = subtreeLength records right n := by
      simp only [subtreeLength, public_lengths same]
    simp only [measureStoreCutoff, reflected, ih]

theorem cutoff_zero {records : Array Record} {data : ByteArray} {n : Nat}
    (fits : ∀ i, i < n → subtreeLength records data i < wordLimit) :
    measureStoreCutoff records data n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [measureStoreCutoff, if_neg (Nat.not_le_of_lt (fits n (Nat.lt_succ_self n)))]
    exact ih (fun i hi => fits i (Nat.lt.step hi))

theorem written_slots_empty {scratch : Address} {n : Nat} {events : List Event}
    (unwritten : events.flatMap (·.writes) = []) (addr : Address) :
    addr ∈ events.flatMap (·.writes) ↔ writtenSlotRange scratch n n addr := by
  rw [unwritten]
  constructor
  · intro h
    exact (List.not_mem_nil h).elim
  · intro h
    obtain ⟨_, low, high, _⟩ := h
    omega

theorem written_slots_add {scratch : Address} {n start : Nat} {first tail : List Event}
    (fits : start ≤ n)
    (store : first.flatMap (·.writes) = (List.range 8).map
      (fun lane => scratch + BitVec.ofNat 64 (8 + 8 * n + lane)))
    (later : ∀ addr, addr ∈ tail.flatMap (·.writes) ↔ writtenSlotRange scratch start n addr)
    (addr : Address) :
    addr ∈ (first ++ tail).flatMap (·.writes) ↔ writtenSlotRange scratch start (n + 1) addr := by
  rw [List.flatMap_append, List.mem_append, store, later]
  constructor
  · rintro (prior | after)
    · obtain ⟨lane, inside, rfl⟩ := List.mem_map.mp prior
      exact ⟨n, fits, Nat.lt_succ_self n, lane, List.mem_range.mp inside, rfl⟩
    · obtain ⟨i, lower, upper, lane, inside, eq⟩ := after
      exact ⟨i, lower, Nat.lt.step upper, lane, inside, eq⟩
  · intro written
    obtain ⟨i, lower, upper, lane, inside, eq⟩ := written
    by_cases same : i = n
    · subst i
      exact Or.inl (List.mem_map.mpr ⟨lane, List.mem_range.mpr inside, eq.symm⟩)
    · exact Or.inr ⟨i, lower, by omega, lane, inside, eq⟩

theorem cutoff_le {records : Array Record} {data : ByteArray} (n : Nat) :
    measureStoreCutoff records data n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold measureStoreCutoff
    split
    · exact Nat.le_refl _
    · omega

def measureCallCutoff (records : Array Record) (data : ByteArray) (capacity : Nat) : Nat :=
  if capacity < scratchSize records.size then records.size
  else measureStoreCutoff records data records.size

theorem measure_slot_unique {scratch : Region} {records : Array Record}
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (i j : Fin records.size) (x y : Fin 8)
    (same : scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + x.val) =
      scratch.base + BitVec.ofNat 64 (8 + 8 * j.val + y.val)) :
    i = j ∧ x = y := by
  have equality := congrArg (· - scratch.base) same
  change scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + x.val) - scratch.base =
    scratch.base + BitVec.ofNat 64 (8 + 8 * j.val + y.val) - scratch.base at equality
  simp only [BitVec.add_comm scratch.base, BitVec.add_sub_cancel] at equality
  have values := congrArg BitVec.toNat equality
  change (8 + 8 * i.val + x.val) % (2 ^ 64) = (8 + 8 * j.val + y.val) % (2 ^ 64) at values
  unfold Region.Valid at valid
  unfold scratchSize at capacity
  have iFit : 8 + 8 * i.val + x.val < 2 ^ 64 := by
    have := i.isLt
    have := x.isLt
    omega
  have jFit : 8 + 8 * j.val + y.val < 2 ^ 64 := by
    have := j.isLt
    have := y.isLt
    omega
  rw [Nat.mod_eq_of_lt iFit, Nat.mod_eq_of_lt jFit] at values
  have bx := x.isLt
  have byy := y.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩


end Rlp.Layout
