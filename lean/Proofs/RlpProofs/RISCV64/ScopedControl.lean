import RlpProofs.RISCV64.DataGrants

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Access CPU)
open Rlp.Baseline (Placement)

def AuthorizedRows (c : Rlp.Layout.Call) (p : Placement) (rows : List (CPU × Op)) : Prop :=
  ∀ row ∈ rows, ∀ a ∈ row.2.accesses row.1, AccessAuthorized c p a

theorem AuthorizedRows.append {c : Rlp.Layout.Call} {p : Placement} {a b : List (CPU × Op)}
    (first : AuthorizedRows c p a) (second : AuthorizedRows c p b) :
    AuthorizedRows c p (a ++ b) := by
  intro row seen access member
  rcases List.mem_append.mp seen with earlier | later
  · exact first row earlier access member
  · exact second row later access member

theorem positionRows_take (s : CPU) (rows : List (Nat × Op)) (n : Nat) :
    positionRows s (rows.take n) = (positionRows s rows).take n := by
  induction rows generalizing s n with
  | nil => simp [positionRows]
  | cons head rows ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [List.take_succ_cons, positionRows, ih]

theorem AuthorizedRows.take {c : Rlp.Layout.Call} {p : Placement} {rows : List (CPU × Op)}
    (covered : AuthorizedRows c p rows) (n : Nat) :
    AuthorizedRows c p (rows.take n) :=
  fun row seen => covered row (List.mem_of_mem_take seen)

/-- A concrete linked path with a work bound and the logical caller regions
    for every data operand. -/
def ScopedControl (r : Routine) (c : Rlp.Layout.Call) (p : Placement) (s out : CPU) (budget : Nat) : Prop :=
  ∃ rows, ControlPath r p.code.base s rows out ∧ rows.length ≤ budget ∧ AuthorizedRows c p rows

theorem ScopedControl.append {r : Routine} {c : Rlp.Layout.Call} {p : Placement}
    {s mid out : CPU} {n m : Nat} (first : ScopedControl r c p s mid n)
    (second : ScopedControl r c p mid out m) : ScopedControl r c p s out (n + m) := by
  obtain ⟨firstRows, firstPath, firstBound, firstScope⟩ := first
  obtain ⟨thenRows, thenPath, thenBound, thenScope⟩ := second
  refine ⟨firstRows ++ thenRows, firstPath.append thenPath, ?_, firstScope.append thenScope⟩
  simp only [List.length_append]
  omega

end Rlp.RISCV64
