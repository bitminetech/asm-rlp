import RlpProofs.RISCV64.MeasureBodyMemory
import RlpProofs.RISCV64.MeasureReverse

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Reference
open Crypto.ARM64.Imported (write64_cells_outside)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem select_cursor (s : CPU) {i : Nat} (limit : i+1 < 2^64)
    (pos : s.reg 14#5 = BitVec.ofNat 64 (i + 1)) :
    (runMeasureSelect s).reg 14#5 = BitVec.ofNat 64 i := by
  have nz : BitVec.ofNat 64 (i + 1) ≠ 0#64 := by
    intro eq
    have wordEq := congrArg BitVec.toNat eq
    change (i + 1) % (2^64) = 0 at wordEq
    rw [Nat.mod_eq_of_lt limit] at wordEq
    omega
  have dec : BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have zero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp [runMeasureSelect, measureSelect, measureOuterGuard, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
    pos, nz, dec, zero]
  split <;> simp [CPU.reg, CPU.put, CPU.advance]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
/-- Only the already processed scratch slots can change during measurement. -/
theorem ReverseMeasure.outside {base scratch : Addr} {rs : Array Record} {data : ByteArray}
    {s out : CPU} {n count : Nat} {over : Bool}
    (run : ReverseMeasure base rs data s n count over out) (limit : n < 2^64)
    (table : s.reg 16#5 = scratch + 8#64) (q : Addr)
    (untouched : ∀ i < n, 8 ≤ (q - cellAt scratch i).toNat) :
    out.mem.cells q = s.mem.cells q := by
  induction run with
  | done s zero pc =>
    exact congrArg (fun mem : Crypto.RISCV64.Memory => mem.cells q) (measure_outer_done s zero).2.2
  | @overflow s out i count pc pos body branch =>
    exact congrArg (fun mem : Crypto.RISCV64.Memory => mem.cells q) (body.memory.trans (measure_select_memory s))
  | @step s value out i before after over loop pos body commit tail ih =>
    have tableFixed : (runMeasureSelect s).reg 16#5 = s.reg 16#5 := by
      apply measure_frame_rows
      have static : measureSelect.all (fun row => decide (16#5 ∉ measureWrites row.2)) = true := by decide +kernel
      exact fun row inRows => of_decide_eq_true (List.all_eq_true.mp static row inRows)
    have scratchValue : value.reg 16#5 = scratch + 8#64 :=
      (body.fixed 16#5 (by decide)).trans (tableFixed.trans table)
    have cursor : value.reg 14#5 = BitVec.ofNat 64 i :=
      (body.fixed 14#5 (by decide)).trans (select_cursor s limit pos)
    let v := value.reg 30#5
    have length : value.reg 30#5 = BitVec.ofNat 64 v.toNat :=
      by
        symm
        apply BitVec.eq_of_toNat_eq
        exact Nat.mod_eq_of_lt v.isLt
    obtain ⟨_, memory, _⟩ := measure_store_effect value commit scratchValue cursor length v.isLt
    have continued : (runMeasureStore value).reg 16#5 = scratch + 8#64 :=
      (show FixedMeasureRegs value (runMeasureStore value) from fixed_rows measureStore value (by decide +kernel))
        16#5 (by decide) |>.trans scratchValue
    have later := ih (by omega : i < 2^64) continued (fun j before => untouched j (by omega))
    rw [later, memory]
    have outside : 8 ≤ (q - cellAt scratch i).toNat := untouched i (by omega)
    exact (write64_cells_outside value.mem _ q _ outside).trans
      (congrArg (fun mem : Crypto.RISCV64.Memory => mem.cells q) (body.memory.trans (measure_select_memory s)))

#print axioms ReverseMeasure.outside

end Rlp.RISCV64
