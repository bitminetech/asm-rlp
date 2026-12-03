import RlpProofs.RISCV64.MeasureReturn

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Access CPU Instruction)
open Crypto.RISCV64.SailPort
open Rlp.Baseline (Placement Event)
open Rlp.Reference

def readySites (r : Routine) (p : Placement) (s : CPU) : List (Nat × Op) → Prop
  | [] => True
  | (off, op) :: tail =>
    (s.pc = r.address p.code.base + BitVec.ofNat 64 off ∧
     s.pc.toNat % 2 = 0 ∧ (op.accesses s).all (Access.permitted s.mem) = true) ∧
    readySites r p (op.step s) tail

def observeSites (s : CPU) : List (Nat × Op) → List Event
  | [] => []
  | (_, op) :: tail => observation op s :: observeSites (op.step s) tail

def applySites (s : CPU) (sites : List (Nat × Op)) : CPU :=
  sites.foldl (fun here site => site.2.step here) s

theorem prefix_of_sites (r : Routine) (p : Placement) (s : CPU) (tick : Nat) (sites : List (Nat × Op))
    (checked : ∀ site ∈ sites,
      r.opAt site.1 = some site.2 ∧ decide (site.2.flow 0 = .ret) = false)
    (ready : readySites r p s sites)
    {tail : List Event} {out : CPU}
    (path : ReturnPath p (fun _ bytes => bytes) (tick + sites.length) (applySites s sites) tail out) :
    ReturnPath p (fun _ bytes => bytes) tick s (observeSites s sites ++ tail) out := by
  induction sites generalizing tick s with
  | nil => simpa [observeSites, applySites] using path
  | cons site sites ih =>
    obtain ⟨off, op⟩ := site
    obtain ⟨⟨pc, align, access⟩, remain⟩ := ready
    obtain ⟨decode, nonreturn⟩ := checked _ List.mem_cons_self
    have first : Ready p.code.base s op := ⟨⟨r, off, pc, decode⟩, align, access⟩
    have more := ih (op.step s) (tick + 1)
      (fun site found => checked site (List.mem_cons_of_mem _ found)) remain
      (by simpa [applySites, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using path)
    have forward : atCallerReturn p op (op.step s) = false := by simp [atCallerReturn, nonreturn]
    have join := ReturnPath.next (p := p) (advance := fun _ bytes => bytes) (tick := tick)
      (s := s) (op := op) (by simpa only [resumeIdle] using first)
      (by simpa only [resumeIdle] using forward) (by simpa only [resumeIdle] using more)
    simpa only [resumeIdle, observeSites, List.cons_append] using join


end Rlp.RISCV64
