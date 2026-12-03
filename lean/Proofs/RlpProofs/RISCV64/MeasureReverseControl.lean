import RlpProofs.RISCV64.MeasureReverse

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Rlp.Reference

theorem ReverseMeasure.control {base : Addr} {rs : Array Record} {data : ByteArray}
    {s out : CPU} {n count : Nat} {over : Bool}
    (passes : ReverseMeasure base rs data s n count over out) (fits : n < 2^64) :
    ∃ rows, ControlPath .measure base s rows out ∧ rows.length ≤ count := by
  induction passes with
  | done s zero pc =>
    refine ⟨[(s, measureOuterGuard)], .cons pc ?_ (.nil _), Nat.le_refl _⟩
    decide +kernel
  | @overflow s out i bound pc position body target =>
    have nz : s.reg 14#5 ≠ 0#64 := by
      intro eq
      rw [position] at eq
      have impossible := congrArg BitVec.toNat eq
      change (i + 1) % 2^64 = 0 at impossible
      rw [Nat.mod_eq_of_lt fits] at impossible
      omega
    obtain ⟨steps, block, length⟩ := body.control
    refine ⟨_, (measure_select_control s pc nz).append block, ?_⟩
    rw [List.length_append]
    change 7 + steps.length ≤ 7 + bound
    omega
  | @step s value out i count next over pc position body commit tail ih =>
    have nz : s.reg 14#5 ≠ 0#64 := by
      intro eq
      rw [position] at eq
      have impossible := congrArg BitVec.toNat eq
      change (i + 1) % 2^64 = 0 at impossible
      rw [Nat.mod_eq_of_lt fits] at impossible
      omega
    have head := measure_select_control s pc nz
    obtain ⟨bodyRows, bodyPath, budget⟩ := body.control
    have store := measure_store_control value commit
    obtain ⟨tailRows, later, tailBound⟩ := ih (by omega : i < 2^64)
    refine ⟨_, ((head.append bodyPath).append store).append later, ?_⟩
    repeat rw [List.length_append]
    change 7 + bodyRows.length + 4 + tailRows.length ≤ 7 + count + 4 + next
    omega

#print axioms ReverseMeasure.control

end Rlp.RISCV64
