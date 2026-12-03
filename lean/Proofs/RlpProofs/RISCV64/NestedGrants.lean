import RlpProofs.RISCV64.ControlCode
import Proofs.ARM64.ImportedCallerEntry

import RlpProofs.RISCV64.DataGrants
import RlpProofs.RISCV64.ControlEffects

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.Baseline (Authority Memory)
open Rlp.Baseline (Placement)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

/-- Hardware realization of an invocation's logical data grants at any
point in the linked execution. No argument-register condition is needed. -/
structure OperandGrants (c : Rlp.Layout.Call) (p : Placement) (authority : Authority) (s : CPU) : Prop where
  readableBytes : ∀ a,
    (c.inputReadable a ∨ c.headerReadable a ∨ p.stack.Contains a ∨
      (∃ region ∈ c.mutableRegions, region.Contains a)) →
    authority.readable a → s.mem.canRead a 1 = true
  writableBytes : ∀ a,
    (p.stack.Contains a ∨ (∃ region ∈ c.mutableRegions, region.Contains a)) →
    authority.writable a → s.mem.canWrite a 1 = true

theorem Entry.operandGrants {c : Rlp.Layout.Call} {p : Placement} {auth : Authority}
    {s : State} (entry : Entry c p auth s) : OperandGrants c p auth s.cpu :=
  ⟨entry.readableBytes, entry.writableBytes⟩

theorem ControlPath.transfer_grants {r : Routine} {c : Rlp.Layout.Call} {p : Placement}
    {auth : Authority} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base s rows out)
    (original : OperandGrants c p auth s) : OperandGrants c p auth out := by
  induction path with
  | nil => exact original
  | @cons s out rows off op pc linked tail ih =>
    apply ih
    constructor
    · intro a covered needed
      have before := original.readableBytes a covered needed
      cases op with
      | core i => exact (i.memory_grants s a 1).2 before
      | shiftRight => exact before
    · intro a covered needed
      have before := original.writableBytes a covered needed
      cases op with
      | core i => exact (i.memory_grants s a 1).1.trans before
      | shiftRight => exact before

theorem ControlPath.transfer_image {r : Routine} {base : Addr} {s out : CPU}
    {rows : List (CPU × Op)} (path : ControlPath r base s rows out)
    (linked : LinkedImage base s)
    (safe : ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true) :
    LinkedImage base out := by
  induction path with
  | nil => exact linked
  | @cons s out rows off op pc parsed tail ih =>
    exact ih (linked.keep op (safe _ List.mem_cons_self))
      (fun row member => safe row (List.mem_cons_of_mem _ member))

theorem ControlPath.data_grants_from {c : Rlp.Layout.Call} {p : Placement} {authority : Authority} {s : CPU}
    (entry : OperandGrants c p authority s) (place : p.valid c authority)
    {r : Routine} {out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base s rows out)
    (access : ∀ row ∈ rows, ∀ a ∈ row.2.accesses row.1, AccessAuthorized c p a) :
    ∀ row ∈ rows, ∀ a ∈ row.2.accesses row.1, a.isData = true →
      a.permitted row.1.mem = true ∧ a.Within (p.footprint c) := by
  intro row member a visited kind
  have scope := access row member a visited
  cases a with
  | fetch => cases kind
  | read addr width =>
    obtain ⟨aligned, admitted⟩ := scope
    refine ⟨?_, fun j hj => (admitted j hj).1⟩
    change (addr.toNat % width.bytes == 0 && row.1.mem.canRead addr width.bytes) = true
    simp only [aligned, beq_self_eq_true, Bool.true_and]
    apply path.read_grants _ row member
    apply caller_read_of_bytes
    intro j inside
    have values := (admitted j inside).2
    apply entry.readableBytes _ values
    rcases values with input | header | stack | mutable
    · exact place.2.2.2.2.2.2.2.1 _ (Or.inl input)
    · exact place.2.2.2.2.2.2.2.1 _ (Or.inr (Or.inl header))
    · exact place.2.2.2.2.2.2.2.1 _ (Or.inr (Or.inr stack))
    · exact (place.2.2.2.2.2.2.2.2 _ (Or.inr mutable)).1
  | write addr width =>
    obtain ⟨aligned, admitted⟩ := scope
    refine ⟨?_, ?_⟩
    · change (addr.toNat % width.bytes == 0 && row.1.mem.canWrite addr width.bytes) = true
      simp only [aligned, beq_self_eq_true, Bool.true_and]
      apply caller_write_of_bytes
      intro j inside
      have initial := entry.writableBytes _ (admitted j inside) (place.2.2.2.2.2.2.2.2 _ (admitted j inside)).2
      exact path.write_grants initial row member
    · intro j inside
      rcases admitted j inside with stack | ⟨w, member, h⟩
      · exact ⟨p.stack, List.mem_cons_of_mem _ List.mem_cons_self, stack⟩
      · exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ member)), h⟩

#print axioms ControlPath.data_grants_from

end Rlp.RISCV64
