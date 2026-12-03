import RlpProofs.RISCV64.MeasureRecordValue

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Instruction)

private def readOnlyScalar : Crypto.RISCV64.Op → Bool
  | .store .. => false
  | _ => true

private theorem readOnly_step (i : Instruction) (s : CPU) (safe : readOnlyScalar i.op = true) :
    (i.step s).mem = s.mem := by
  obtain ⟨op, n⟩ := i
  cases op <;> simp [readOnlyScalar, Instruction.step] at safe ⊢
  split <;> rfl

private def readonlyOp : Op → Bool
  | .core (.core (.core (.scalar i))) => readOnlyScalar i.op
  | _ => false

private theorem readonly_step (op : Op) (s : CPU) (safe : readonlyOp op = true) :
    (op.step s).mem = s.mem := by
  cases op with
  | shiftRight => cases safe
  | core i =>
    cases i with
    | core i =>
      cases i with
      | core i =>
        cases i with
        | scalar i => exact readOnly_step i s safe
        | _ => all_goals cases safe
      | _ => all_goals cases safe
    | _ => all_goals cases safe

private theorem memory_rows (rows : List (Nat × Op)) (s : CPU)
    (safe : rows.all (fun row => readonlyOp row.2) = true) :
    (rows.foldl (fun st row => row.2.step st) s).mem = s.mem := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    have next : (readonlyOp row.2 && rows.all (fun row => readonlyOp row.2)) = true := safe
    have goals := Bool.and_eq_true_iff.mp next
    simp only [List.foldl_cons]
    rw [ih _ goals.2]
    exact readonly_step _ _ goals.1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem memory_finish_leaf (s : CPU) (single low : Bool) :
    (runMeasureLeaf s single low).mem = s.mem := by
  unfold runMeasureLeaf
  split
  · exact memory_rows measureLowLeaf s (by decide)
  · let init := if single then runLeafIfSingle s else runLeafIfMultiple s
    have before : init.mem = s.mem := by
      unfold init
      split
      · exact memory_rows (measureLowLeaf.take 7) _ (by decide)
      · exact memory_rows (measureLowLeaf.take 2) _ (by decide)
    let calculated := HeaderLoop.leaf.addStep (HeaderLoop.leaf.calculate init)
    have memory : calculated.mem = s.mem := (HeaderLoop.leaf.finish_effect init).1.trans before
    change (if calculated.pc == s.pc + 0x9a#64 then calculated else measureStoreJump.step calculated).mem = s.mem
    split
    · exact memory
    · exact (readonly_step measureStoreJump calculated (by decide)).trans memory

private theorem memory_child_scan {base : Crypto.RISCV64.Addr} {s out : CPU}
    {count : Nat} {over : Bool} (scan : ChildScan base s count over out) : out.mem = s.mem := by
  induction scan with
  | done s pc test => exact (measure_child_done s test).2.2
  | overflow s pc endPC => exact memory_rows (measureChild.take 6) s (by decide)
  | @step s out count over pc back rest ih =>
    exact ih.trans (memory_rows measureChild s (by decide))

theorem MeasureRecordBody.memory {base : Crypto.RISCV64.Addr} {rs : Array Rlp.Reference.Record}
    {data : ByteArray} {i count : Nat} {s out : CPU} (body : MeasureRecordBody base rs data i s count out) :
    out.mem = s.mem := by
  cases body with
  | leaf kind rows trace budget =>
    exact memory_finish_leaf s _ _
  | @list after count over kind pc scan =>
    have setup := memory_rows measureListSetup s (by decide)
    have sum := (memory_child_scan scan).trans setup
    cases over
    · exact (HeaderLoop.list.finish_effect after).1.trans sum
    · exact sum

theorem MeasureRecordBody.fixed {base : Crypto.RISCV64.Addr} {rs : Array Rlp.Reference.Record}
    {data : ByteArray} {i count : Nat} {s out : CPU} (body : MeasureRecordBody base rs data i s count out) :
    FixedMeasureRegs s out := by
  cases body with
  | leaf kind rows trace budget => exact measure_leaf_fixed s _ _
  | @list after count over kind pc scan => exact measure_list_fixed s after count over scan

theorem measure_select_memory (s : CPU) : (runMeasureSelect s).mem = s.mem :=
  memory_rows measureSelect s (by decide +kernel)

#print axioms MeasureRecordBody.memory
#print axioms MeasureRecordBody.fixed

end Rlp.RISCV64
