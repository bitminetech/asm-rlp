import RlpProofs.RISCV64.IdlePrefix

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Rlp.Baseline (Event Placement)

/-- A sequence of architectural instructions at certified offsets in the
    exact linked image. The CPU state attached to a row is its input state. -/
inductive ControlPath (r : Routine) (base : Addr) :
    CPU → List (CPU × Op) → CPU → Prop where
  | nil (s : CPU) : ControlPath r base s [] s
  | cons {s out : CPU} {ops : List (CPU × Op)} {off : Nat} {op : Op}
      (pc : s.pc = r.address base + BitVec.ofNat 64 off)
      (table : r.opAt off = some op)
      (tail : ControlPath r base (op.step s) ops out) :
      ControlPath r base s ((s,op) :: ops) out

theorem ControlPath.append {r : Routine} {base : Addr} {s mid out : CPU} {a b : List (CPU × Op)}
    (first : ControlPath r base s a mid) (later : ControlPath r base mid b out) :
    ControlPath r base s (a ++ b) out := by
  induction first with
  | nil => exact later
  | cons pc table _ ih => exact .cons pc table (ih later)

def positionRows (s : CPU) : List (Nat × Op) → List (CPU × Op)
  | [] => []
  | (_, op) :: tail => (s,op) :: positionRows (op.step s) tail

theorem ControlPath.of_rows {r : Routine} {base : Addr} {s : CPU} (rows : List (Nat × Op))
    (site : ∀ row ∈ rows, r.opAt row.1 = some row.2)
    (positions : ∀ j (inRange : j < rows.length),
      ((rows.take j).foldl (fun here row => row.2.step here) s).pc =
        r.address base + BitVec.ofNat 64 rows[j].1) :
    ControlPath r base s (positionRows s rows) (applySites s rows) := by
  induction rows generalizing s with
  | nil => exact .nil s
  | cons row rows ih =>
    have link := positions 0 (by simp)
    apply ControlPath.cons link (site row List.mem_cons_self)
    apply ih
    · intro row member
      exact site row (List.mem_cons_of_mem _ member)
    · intro j inside
      have next := positions (j+1) (by simpa using Nat.succ_lt_succ inside)
      exact next

theorem ControlPath.prependReturn {r : Routine} {s middle : CPU} {ops : List (CPU × Op)}
    {p : Placement} (tick : Nat) (prefixPath : ControlPath r p.code.base s ops middle)
    (allowed : ∀ row ∈ ops, row.1.pc.toNat % 2 = 0 ∧
      (row.2.accesses row.1).all (Access.permitted row.1.mem) = true ∧
      atCallerReturn p row.2 (row.2.step row.1) = false)
    {tail : List Event} {out : CPU}
    (last : ReturnPath p (fun _ bytes => bytes) (tick + ops.length) middle tail out) :
    ReturnPath p (fun _ bytes => bytes) tick s
      ((ops.map fun row => observation row.2 row.1) ++ tail) out := by
  induction prefixPath generalizing tick with
  | nil => simpa using last
  | @cons s middle ops off op pc parsed _ ih =>
    have valid := allowed _ List.mem_cons_self
    have ready : Ready p.code.base s op := ⟨⟨r, off, pc, parsed⟩, valid.1, valid.2.1⟩
    have rest := ih (tick + 1) (fun row passed => allowed row (List.mem_cons_of_mem _ passed))
      (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using last)
    have joined := ReturnPath.next (p := p) (advance := fun _ bytes => bytes) (tick := tick)
      (s := s) (op := op) (by simpa only [resumeIdle] using ready)
      (by simpa only [resumeIdle] using valid.2.2) (by simpa only [resumeIdle] using rest)
    simpa only [resumeIdle, List.map_cons, List.cons_append] using joined

#print axioms ControlPath.prependReturn

end Rlp.RISCV64
