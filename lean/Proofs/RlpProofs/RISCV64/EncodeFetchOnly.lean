import RlpProofs.RISCV64.ScopedControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Rlp.Baseline (Placement)
open Rlp.Layout (Call)

private def scalarNoMemory : Crypto.RISCV64.Op → Bool
  | .load .. | .store .. => false
  | _ => true

def encoderFetchOnly : Op → Bool
  | .shiftRight .. | .core (.core (.core (.sub ..))) | .core (.core (.core (.jal ..))) => true
  | .core (.core (.core (.scalar i))) => scalarNoMemory i.op
  | _ => false

theorem encoder_fetch_only_access (op : Op) (s : CPU) (quiet : encoderFetchOnly op = true) :
    op.accesses s = [.fetch s.pc op.width] := by
  cases op with
  | shiftRight => rfl
  | core i =>
    cases i with
    | core i =>
      cases i with
      | core i =>
        cases i with
        | sub | jal => rfl
        | scalar i =>
          obtain ⟨shape,width⟩ := i
          cases shape <;> first | rfl | cases quiet
        | _ => cases quiet
      | _ => all_goals cases quiet
    | _ => all_goals cases quiet

theorem encoder_fetch_row {c : Call} {p : Placement} (s : CPU) (op : Op)
    (quiet : encoderFetchOnly op = true) :
    AuthorizedRows c p [(s,op)] := by
  intro row seen a member
  obtain rfl := List.mem_singleton.mp seen
  rw [encoder_fetch_only_access op s quiet] at member
  obtain rfl := List.mem_singleton.mp member
  exact True.intro

theorem encoder_fetch_rows {c : Call} {p : Placement} (s : CPU) (sites : List (Nat × Op))
    (quiet : sites.all (fun row => encoderFetchOnly row.2) = true) :
    AuthorizedRows c p (positionRows s sites) := by
  induction sites generalizing s with
  | nil => simp [AuthorizedRows, positionRows]
  | cons row tail ih =>
    obtain ⟨first,next⟩ := Bool.and_eq_true_iff.mp quiet
    exact (encoder_fetch_row s row.2 first).append (ih (row.2.step s) next)

#print axioms encoder_fetch_rows

end Rlp.RISCV64
