import RlpProofs.RISCV64.ControlAuthority

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Keccak256 (byteLength)

private theorem codeLength_word (r : Routine) : byteLength r.instructions + 2 < 2^64 := by
  cases r <;> decide +kernel

private theorem equal_site {r : Routine} {base : Addr} {i j : Nat} {left right : Op}
    (first : r.opAt i = some left) (second : r.opAt j = some right)
    (address : r.address base + BitVec.ofNat 64 i = r.address base + BitVec.ofNat 64 j) : left = right := by
  have boundI := Nat.lt_trans (Routine.offset_bound first) (codeLength_word r)
  have boundJ := Nat.lt_trans (Routine.offset_bound second) (codeLength_word r)
  have same := congrArg (· - r.address base) address
  simp only [BitVec.add_comm (r.address base), BitVec.add_sub_cancel] at same
  have word := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt boundI, Nat.mod_eq_of_lt boundJ] at word
  exact Option.some.inj (first.symm.trans (word ▸ second))

/-- Paths that continue until leaving the routine have identical architectural
    instructions and states. The offset range is checked on the linked image. -/
theorem ControlPath.unique_exit {r : Routine} {base : Addr} {s a b : CPU} {left right : List (CPU × Op)}
    (first : ControlPath r base s left a) (second : ControlPath r base s right b)
    (ends : ∀ off < byteLength r.instructions + 2,
      a.pc ≠ r.address base + BitVec.ofNat 64 off ∧ b.pc ≠ r.address base + BitVec.ofNat 64 off) :
    left = right ∧ a = b := by
  induction first generalizing right b with
  | nil s =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | cons pc parsed tail =>
      exact False.elim ((ends _ (Routine.offset_bound parsed)).1 pc)
  | @cons s a rows i op pc parsed tail ih =>
    cases second with
    | nil =>
      exact False.elim ((ends _ (Routine.offset_bound parsed)).2 pc)
    | @cons _ b otherRows j otherOp otherPC otherParsed otherTail =>
      have equal := equal_site parsed otherParsed (pc.symm.trans otherPC)
      subst otherOp
      have later := ih otherTail ends
      exact ⟨congrArg ((s,op) :: ·) later.1, later.2⟩

#print axioms ControlPath.unique_exit

end Rlp.RISCV64
