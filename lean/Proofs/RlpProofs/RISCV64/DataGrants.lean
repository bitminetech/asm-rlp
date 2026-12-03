import RlpProofs.RISCV64.ControlCode
import Proofs.ARM64.ImportedCallerEntry

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.Baseline (Authority Memory)
open Rlp.Baseline (Placement)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

theorem ControlPath.permissions {r : Routine} {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r base s rows out) :
    ∀ row ∈ rows, ∀ a, row.1.mem.perm a = s.mem.perm a := by
  induction path with
  | nil => simp
  | @cons s out rows off op pc parsed tail ih =>
    intro row member a
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    · exact (ih row later a).trans (op.permissions s a)

/-- Concrete permitted readable and writable buffers at an architectural
    instruction. The entry authority supplies permissions on all these bytes. -/
def AccessAuthorized (c : Rlp.Layout.Call) (p : Placement) : Access → Prop
  | .fetch .. => True
  | .read addr width =>
    addr.toNat % width.bytes = 0 ∧ ∀ j < width.bytes,
      let a := addr + BitVec.ofNat 64 j
      p.footprint c a ∧ (c.inputReadable a ∨ c.headerReadable a ∨ p.stack.Contains a ∨
        ∃ w ∈ c.mutableRegions, w.Contains a)
  | .write addr width =>
    addr.toNat % width.bytes = 0 ∧ ∀ j < width.bytes,
      let a := addr + BitVec.ofNat 64 j
      p.stack.Contains a ∨ ∃ w ∈ c.mutableRegions, w.Contains a

theorem ControlPath.read_grants {r : Routine} {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r base s rows out) {a : Addr} {n : Nat} (before : s.mem.canRead a n = true) :
    ∀ row ∈ rows, row.1.mem.canRead a n = true := by
  induction path with
  | nil => simp
  | @cons s out rows off op pc parsed tail ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · exact before
    · have kept : (op.step s).mem.canRead a n = true := by
        cases op with
        | core i => exact (i.memory_grants s a n).2 before
        | shiftRight => exact before
      exact ih kept row later

theorem ControlPath.write_grants {r : Routine} {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r base s rows out) {a : Addr} {n : Nat} (before : s.mem.canWrite a n = true) :
    ∀ row ∈ rows, row.1.mem.canWrite a n = true := by
  induction path with
  | nil => simp
  | @cons s out rows off op pc parsed tail ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · exact before
    · have kept : (op.step s).mem.canWrite a n = true := by
        cases op with
        | core i => exact (i.memory_grants s a n).1.trans before
        | shiftRight => exact before
      exact ih kept row later

theorem Entry.data_grants {c : Rlp.Layout.Call} {p : Placement} {authority : Authority} {state : State}
    (entry : Entry c p authority state) (place : p.valid c authority)
    {r : Routine} {out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base state.cpu rows out)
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

#print axioms Entry.data_grants

end Rlp.RISCV64
