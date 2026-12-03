import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction)

private def scalarWrites : Crypto.RISCV64.Op → List Reg
  | .add d .. | .addw d .. | .and d .. | .or d .. | .xor d .. | .addi d ..
  | .andi d .. | .slli d .. | .srli d .. | .slliw d .. | .srliw d .. | .auipc d ..
  | .load _ d .. => [d]
  | .store .. | .branch .. | .jump .. | .ret => []

private theorem scalarFrame (i : Instruction) (s : CPU) (r : Reg)
    (kept : r ∉ scalarWrites i.op) : (i.step s).reg r = s.reg r := by
  obtain ⟨op, bytes⟩ := i
  by_cases zero : r = 0#5
  · simp [zero, CPU.reg]
  cases op <;> simp [scalarWrites, Instruction.step, zero] at kept ⊢
  all_goals try simp [kept]
  all_goals first | rfl | split <;> rfl

def measureWrites : Op → List Reg
  | .core (.core (.core (.scalar i))) => scalarWrites i.op
  | _ => (List.range 32).map (BitVec.ofNat 5)

theorem measure_frame_op (op : Op) (s : CPU) (r : Reg)
    (kept : r ∉ measureWrites op) : (op.step s).reg r = s.reg r := by
  cases op with
  | shiftRight dst src count =>
    exact False.elim (kept (List.mem_map.mpr ⟨r.toNat, List.mem_range.mpr r.isLt, (by simp [BitVec.ofNat_toNat])⟩))
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalarFrame i s r kept
        | _ => all_goals exact False.elim (kept (List.mem_map.mpr
            ⟨r.toNat, List.mem_range.mpr r.isLt, (by simp [BitVec.ofNat_toNat])⟩))
      | _ => all_goals exact False.elim (kept (List.mem_map.mpr
            ⟨r.toNat, List.mem_range.mpr r.isLt, (by simp [BitVec.ofNat_toNat])⟩))
    | _ => all_goals exact False.elim (kept (List.mem_map.mpr
        ⟨r.toNat, List.mem_range.mpr r.isLt, (by simp [BitVec.ofNat_toNat])⟩))

theorem measure_frame_rows (rows : List (Nat × Op)) (s : CPU) (r : Reg)
    (kept : ∀ row ∈ rows, r ∉ measureWrites row.2) :
    (rows.foldl (fun st row => row.2.step st) s).reg r = s.reg r := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun y member => kept y (List.mem_cons_of_mem _ member))]
    exact measure_frame_op row.2 s r (kept _ List.mem_cons_self)

end Rlp.RISCV64
