import RlpProofs.RISCV64.ControlEffects
import RlpProofs.RISCV64.ScopedControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (fetchFootprint)

open Crypto.Baseline (Authority Region)
open Rlp.Baseline (Placement Event SafeTrace StackAccess)
open Rlp.Layout

/-- Logical read eligibility at the point each measured byte is accessed. -/
def ReadsAfterWrites (c : Call) (p : Placement) : List Addr → List Event → Prop
  | _, [] => True
  | written, e :: rest =>
      (∀ a ∈ e.reads, c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ a ∈ written) ∧
      ReadsAfterWrites c p (e.writes ++ written) rest

theorem ReadsAfterWrites.append {c : Call} {p : Placement} {written : List Addr}
    {first second : List Event}
    (earlier : ReadsAfterWrites c p written first)
    (later : ReadsAfterWrites c p (first.foldl (fun w e => e.writes ++ w) written) second) :
    ReadsAfterWrites c p written (first ++ second) := by
  induction first generalizing written with
  | nil => exact later
  | cons head tail ih => exact ⟨earlier.1, ih earlier.2 later⟩

private theorem addressSpan_mem {a q : Addr} {n : Nat} (h : q ∈ addressSpan a n) :
    ∃ j < n, q = a + BitVec.ofNat 64 j := by
  obtain ⟨j, below, exactAddr⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp below, exactAddr.symm⟩

private theorem fetchFootprint_pos (s : CPU) : 0 < fetchFootprint s.mem s.pc := by
  unfold fetchFootprint
  split <;> decide

private theorem fetchFootprint_small (s : CPU) : fetchFootprint s.mem s.pc ≤ 4 := by
  unfold fetchFootprint
  split <;> decide

theorem ControlPath.safe_observations {r : Routine} {c : Call} {p : Placement} {auth : Authority}
    {s out : CPU} {rows : List (CPU × Op)} {written : List Addr}
    (path : ControlPath r p.code.base s rows out)
    (valid : p.valid c auth) (access : AuthorizedRows c p rows)
    (code : ∀ row ∈ rows, ∀ j < 4, p.code.Contains (row.1.pc + BitVec.ofNat 64 j))
    (stack : ∀ event rest, (rows.map fun row => observation row.2 row.1) = event :: rest ∨
        (∃ prev, rows.map (fun row => observation row.2 row.1) = prev ++ event :: rest) →
        StackAccess p.stack event rest)
    (temporal : ReadsAfterWrites c p written (rows.map fun row => observation row.2 row.1)) :
    SafeTrace c p auth written (rows.map fun row => observation row.2 row.1) := by
  have readGrant := valid.2.2.2.2.2.2.2.1
  have writeGrant := valid.2.2.2.2.2.2.2.2
  have codeGrant := valid.2.2.2.2.2.2.1
  induction path generalizing written with
  | nil => exact True.intro
  | @cons before out rows off op pc parsed tail ih =>
    refine ⟨?_, ?_, ?_, ?_, stack _ _ (Or.inl rfl), ?_⟩
    · change before.pc ∈ addressSpan before.pc (fetchFootprint before.mem before.pc)
      apply List.mem_map.mpr
      exact ⟨0, List.mem_range.mpr (fetchFootprint_pos before), by simp⟩
    · intro a seen
      obtain ⟨j, small, rfl⟩ := addressSpan_mem seen
      have held := code (before,op) List.mem_cons_self j
        (Nat.lt_of_lt_of_le small (fetchFootprint_small before))
      exact ⟨held, codeGrant _ held⟩
    · intro a seen
      have now := temporal.1 a seen
      obtain ⟨operand, member, lane⟩ := List.mem_flatMap.mp seen
      cases operand with
      | fetch => simp at lane
      | write => simp at lane
      | read addr width =>
        obtain ⟨j, small, rfl⟩ := addressSpan_mem lane
        have scope := (access (before,op) List.mem_cons_self _ member).2 j small
        refine ⟨?_, now⟩
        rcases scope.2 with arg | header | inStack | inMutable
        · exact readGrant _ (Or.inl arg)
        · exact readGrant _ (Or.inr (Or.inl header))
        · exact readGrant _ (Or.inr (Or.inr inStack))
        · exact (writeGrant _ (Or.inr inMutable)).1
    · intro a seen
      obtain ⟨operand, member, lane⟩ := List.mem_flatMap.mp seen
      cases operand with
      | fetch => simp at lane
      | read => simp at lane
      | write addr width =>
        obtain ⟨j, small, rfl⟩ := addressSpan_mem lane
        have whereAt := (access (before,op) List.mem_cons_self _ member).2 j small
        exact ⟨(writeGrant _ whereAt).2, whereAt⟩
    · exact ih (fun row mem => access row (List.mem_cons_of_mem _ mem))
        (fun row mem => code row (List.mem_cons_of_mem _ mem))
        (fun e rest suffix => stack e rest (Or.inr (by
          rcases suffix with exactTail | ⟨prev, appendTail⟩
          · exact ⟨[observation op before], congrArg (observation op before :: ·) exactTail⟩
          · exact ⟨observation op before :: prev, congrArg (observation op before :: ·) appendTail⟩)))
        temporal.2

#print axioms ControlPath.safe_observations

end Rlp.RISCV64
