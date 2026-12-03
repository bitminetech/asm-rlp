import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU)
open Rlp.Baseline (Placement Event StackAccess)

private theorem calleeSaved_sp : 2#5 ∈ calleeSaved := by decide

theorem ControlPath.measure_observed_sp {base : Crypto.RISCV64.Addr} {s out : CPU}
    {rows : List (CPU × Op)} (path : ControlPath .measure base s rows out) :
    ∀ event ∈ rows.map (fun row => observation row.2 row.1), event.sp = s.reg 2#5 := by
  induction path with
  | nil s => simp
  | @cons before out rows off op pc table tail ih =>
    intro event seen
    rcases List.mem_cons.mp seen with rfl | later
    · rfl
    · have one : ControlPath .measure base before [(before,op)] (op.step before) :=
        .cons pc table (.nil _)
      exact (ih event later).trans (one.measure_saved calleeSaved_sp)

theorem ControlPath.measure_stack {c : Rlp.Layout.Call} {p : Placement} {auth : Crypto.Baseline.Authority}
    {state : State} {out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .measure p.code.base state.cpu rows out)
    (entry : Entry c p auth state) (noStack : p.stack.bytes = 0) :
    ∀ event rest, rows.map (fun row => observation row.2 row.1) = event :: rest ∨
      (∃ preceding, rows.map (fun row => observation row.2 row.1) = preceding ++ event :: rest) →
      StackAccess p.stack event rest := by
  intro event rest seen
  have member : event ∈ rows.map (fun row => observation row.2 row.1) := by
    rcases seen with direct | ⟨preceding, equation⟩
    · rw [direct]
      exact List.mem_cons_self
    · rw [equation]
      exact List.mem_append_right _ List.mem_cons_self
  have sp := path.measure_observed_sp event member
  unfold StackAccess
  constructor
  · rw [sp, entry.sp, noStack]
    simp
  · intro addr operand inside
    have h : p.stack.base.toNat ≤ addr.toNat ∧ addr.toNat < p.stack.base.toNat + p.stack.bytes := inside
    omega

#print axioms ControlPath.measure_stack

end Rlp.RISCV64
