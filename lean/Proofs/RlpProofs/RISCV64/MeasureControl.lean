import RlpProofs.RISCV64.ControlPath
import RlpProofs.RISCV64.MeasureStore
import RlpProofs.RISCV64.MeasureSelect
import RlpProofs.RISCV64.MeasureList

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem measure_prelude_control {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base) :
    ControlPath .measure base s (positionRows s measurePrelude) (runMeasurePrelude s) := by
  exact ControlPath.of_rows measurePrelude measure_prelude_sites (by
    intro j bound
    have short : j < 9 := bound
    interval_cases j <;> simp [measurePrelude, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, pc, BitVec.add_assoc])

theorem measure_store_control {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0xb6#64) :
    ControlPath .measure base s (positionRows s measureStore) (runMeasureStore s) := by
  exact ControlPath.of_rows measureStore measure_store_sites (by
    intro j bound
    have short : j < 4 := bound
    interval_cases j <;> simp [measureStore, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, pc, BitVec.add_assoc])

theorem measure_list_setup_control {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0x6c#64) :
    ControlPath .measure base s (positionRows s measureListSetup) (runMeasureListSetup s) := by
  exact ControlPath.of_rows measureListSetup measure_list_setup_sites (by
    intro j bound
    have short : j < 4 := bound
    interval_cases j <;> simp [measureListSetup, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, pc, BitVec.add_assoc])

theorem measure_select_control {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0x1c#64) (continues : s.reg 14#5 ≠ 0#64) :
    ControlPath .measure base s (positionRows s measureSelect) (runMeasureSelect s) := by
  exact ControlPath.of_rows measureSelect measure_select_sites (by
    intro j bound
    have short : j < 7 := bound
    have zero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    interval_cases j <;> simp [measureSelect, measureOuterGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Branch.taken, continues, zero, pc, BitVec.add_assoc])

#print axioms measure_prelude_control
#print axioms measure_store_control
#print axioms measure_list_setup_control
#print axioms measure_select_control

private def stepBeforeCarry (s : CPU) : CPU := applySites s (measureChild.take 5)

private theorem child_back_guards (s : CPU) (back : (runMeasureChild s).pc = s.pc) :
    (s.reg 28#5).ult (s.reg 7#5) = true ∧
    ((stepBeforeCarry s).reg 30#5).ult ((stepBeforeCarry s).reg 29#5) = false := by
  have choice : ∀ (a b : Bool),
      (if a then 0#64 else 30#64) + (if b then 62#64 else 0#64) = 0#64 →
      a = true ∧ b = false := by decide
  suffices formula : (runMeasureChild s).pc = s.pc +
      ((if (s.reg 28#5).ult (s.reg 7#5) then 0#64 else 30#64) +
       (if ((stepBeforeCarry s).reg 30#5).ult ((stepBeforeCarry s).reg 29#5) then 62#64 else 0#64)) by
    apply choice
    rw [formula] at back
    have diff := congrArg (· - s.pc) back
    simpa only [BitVec.add_comm s.pc, BitVec.add_sub_cancel, BitVec.sub_self] using diff
  unfold runMeasureChild stepBeforeCarry applySites
  simp only [measureChild, measureChildGuard, List.foldl_cons, List.foldl_nil, List.take_succ_cons, List.take_zero,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases first : (s.reg 28#5).ult (s.reg 7#5) = true
  · simp [Crypto.RISCV64.Branch.taken, first, BitVec.add_assoc]
    split <;> simp_all [BitVec.add_assoc]
  · simp [Crypto.RISCV64.Branch.taken, first, BitVec.add_assoc]
    split <;> simp_all [BitVec.add_assoc]

private theorem child_carry_guard (s : CPU) (atOverflow : (runMeasureChildCarry s).pc = s.pc + 0x52#64) :
    (s.reg 28#5).ult (s.reg 7#5) = true := by
  by_contra first
  have backwards : (s.reg 28#5).ult (s.reg 7#5) = false := by
    cases h : (s.reg 28#5).ult (s.reg 7#5) <;> simp_all
  simp only [runMeasureChildCarry, measureChild, measureChildGuard, List.foldl_cons, List.foldl_nil,
    List.take_succ_cons, List.take_zero, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] at atOverflow
  simp [Crypto.RISCV64.Branch.taken, backwards, BitVec.add_assoc] at atOverflow
  split at atOverflow
  all_goals
    simp only [Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc] at atOverflow
    have cancelled := congrArg (· - s.pc) atOverflow
    simp only [BitVec.add_comm s.pc, BitVec.add_sub_cancel] at cancelled
    simp at cancelled

theorem measure_child_rows_control {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0x78#64)
    (forward : (s.reg 28#5).ult (s.reg 7#5) = true)
    (notCarry : ((stepBeforeCarry s).reg 30#5).ult ((stepBeforeCarry s).reg 29#5) = false) :
    ControlPath .measure base s (positionRows s measureChild) (runMeasureChild s) := by
  exact ControlPath.of_rows measureChild measure_child_sites (by
    intro j bound
    have short : j < 11 := bound
    simp [stepBeforeCarry, applySites, measureChild, measureChildGuard, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken, forward] at notCarry
    interval_cases j <;> simp [measureChild, measureChildGuard, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
      forward, notCarry, pc, BitVec.add_assoc])

theorem measure_child_carry_control {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0x78#64)
    (endPC : (runMeasureChildCarry s).pc = Routine.measure.address base + 0xca#64) :
    ControlPath .measure base s (positionRows s (measureChild.take 6)) (runMeasureChildCarry s) := by
  have forward : (s.reg 28#5).ult (s.reg 7#5) = true := child_carry_guard s (by
    rw [endPC, pc, BitVec.add_assoc]
    rfl)
  exact ControlPath.of_rows (measureChild.take 6) (fun row member =>
    measure_child_sites row (List.mem_of_mem_take member)) (by
    intro j bound
    have short : j < 6 := bound
    interval_cases j <;> simp [measureChild, measureChildGuard, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
      forward, pc, BitVec.add_assoc])

theorem measure_child_iteration_control {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0x78#64)
    (back : (runMeasureChild s).pc = s.pc) :
    ControlPath .measure base s (positionRows s measureChild) (runMeasureChild s) := by
  obtain ⟨forward, notCarry⟩ := child_back_guards s back
  exact measure_child_rows_control s pc forward notCarry

theorem ChildScan.control {base : Addr} {s out : CPU} {count : Nat} {over : Bool}
    (path : ChildScan base s count over out) :
    ∃ rows, ControlPath .measure base s rows out ∧ rows.length = count := by
  induction path with
  | done s pc same =>
    refine ⟨[(s, measureChildGuard)], .cons pc ?_ (.nil _), rfl⟩
    decide +kernel
  | overflow s pc endPC =>
    exact ⟨_, measure_child_carry_control s pc endPC, rfl⟩
  | @step s out count over pc back tail ih =>
    obtain ⟨rows, proof, exactLength⟩ := ih
    obtain ⟨forward, notCarry⟩ := child_back_guards s back
    refine ⟨_, (measure_child_rows_control s pc forward notCarry).append proof, ?_⟩
    rw [List.length_append, exactLength]
    rfl

#print axioms ChildScan.control

end Rlp.RISCV64
