import RlpProofs.RISCV64.MeasureWritten
import RlpProofs.RISCV64.MeasureHeaderScope

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Rlp.Baseline (Placement)
open Rlp.Layout

private theorem free_read_eligibility {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement} {extra : Addr → Prop}
    (s : CPU) (op : Op) (h : freeOperand op = true) :
    ∀ a ∈ op.accesses s, EligibleRead c p extra a := by
  cases op with
  | shiftRight => cases h
  | core i =>
    cases i with
    | core i =>
      cases i with
      | core i =>
        cases i with
        | scalar i =>
          obtain ⟨inner, width⟩ := i
          cases inner <;> simp [freeOperand, Op.accesses,
            Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at h ⊢
          all_goals first | exact True.intro | contradiction
        | _ => all_goals cases h
      | _ => all_goals cases h
    | _ => all_goals cases h

theorem eligible_free_rows {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement} {extra : Addr → Prop}
    (rows : List (Nat × Op)) (s : CPU)
    (free : rows.all (fun row => freeOperand row.2) = true) :
    EligibleRows c p extra (positionRows s rows) := by
  induction rows generalizing s with
  | nil => simp [positionRows, EligibleRows]
  | cons row rows ih =>
    have flags : (freeOperand row.2 && rows.all (fun row => freeOperand row.2)) = true := free
    obtain ⟨one, more⟩ := Bool.and_eq_true_iff.mp flags
    intro here member
    rcases List.mem_cons.mp member with rfl | rest
    · exact free_read_eligibility s row.2 one
    · exact ih _ more here rest

theorem EligibleRows.append {c : Call} {p : Placement} {extra : Addr → Prop}
    {one two : List (CPU × Op)} (first : EligibleRows c p extra one)
    (thenRows : EligibleRows c p extra two) : EligibleRows c p extra (one ++ two) := by
  intro row seen
  rcases List.mem_append.mp seen with left | right
  · exact first row left
  · exact thenRows row right

theorem EligibleRows.take {c : Call} {p : Placement} {extra : Addr → Prop}
    {rows : List (CPU × Op)} (safe : EligibleRows c p extra rows) (n : Nat) :
    EligibleRows c p extra (rows.take n) :=
  fun row member => safe row (List.mem_of_mem_take member)

end Rlp.RISCV64

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Rlp.Baseline (Placement)
open Rlp.Layout

theorem EligibleRows.mono {c : Call} {p : Placement} {extra more : Addr → Prop}
    {rows : List (CPU × Op)} (safe : EligibleRows c p extra rows)
    (sub : ∀ a, extra a → more a) : EligibleRows c p more rows := by
  intro row observed access bracket
  have approved := safe row observed access bracket
  cases access with
  | fetch | write => exact True.intro
  | read addr w =>
    intro lane bound
    rcases approved lane bound with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (sub _ h)))

/-- Linked rows whose reads lie in immutable grants or a specified set of
    previously committed mutable bytes. The latter may be empty. -/
def EligibleControl (r : Routine) (c : Call) (p : Placement) (extra : Addr → Prop)
    (s out : CPU) (limit : Nat) : Prop :=
  ∃ rows, ControlPath r p.code.base s rows out ∧ rows.length ≤ limit ∧ EligibleRows c p extra rows

theorem EligibleControl.append {r : Routine} {c : Call} {p : Placement} {extra : Addr → Prop}
    {s mid out : CPU} {n m : Nat} (first : EligibleControl r c p extra s mid n)
    (second : EligibleControl r c p extra mid out m) : EligibleControl r c p extra s out (n+m) := by
  obtain ⟨rows, before, beforeLength, beforeReads⟩ := first
  obtain ⟨later, after, afterLength, afterReads⟩ := second
  exact ⟨rows ++ later, before.append after, by rw [List.length_append]; omega, beforeReads.append afterReads⟩

end Rlp.RISCV64
