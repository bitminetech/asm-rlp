import RlpProofs.RISCV64.MeasureFrame
import RlpProofs.RISCV64.ControlPath

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)

def encodeWrites : Op → List Reg
  | .shiftRight dst .. | .core (.core (.core (.sub dst ..))) => [dst]
  | .core (.core (.core (.jal dst ..))) => [dst]
  | op => measureWrites op

private theorem read_only_other (s : CPU) {r dst : Reg} (away : r ≠ dst) (data : Addr) :
    ((s.advance 4).put dst data).reg r = s.reg r := by
  by_cases zero : r = 0
  · simp only [zero, Crypto.RISCV64.reg_zero]
  · simp only [Crypto.RISCV64.reg_put, if_neg zero, if_neg away, Crypto.RISCV64.reg_advance]

theorem encode_frame_op (op : Op) (s : CPU) (r : Reg)
    (kept : r ∉ encodeWrites op) : (op.step s).reg r = s.reg r := by
  cases op with
  | shiftRight dst src amount =>
    exact read_only_other s (fun hit => kept (List.mem_singleton.mpr hit)) _
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | sub dst x y =>
          exact read_only_other s (fun hit => kept (List.mem_singleton.mpr hit)) _
        | jal dst rel =>
          have test : r ≠ dst := fun hit => kept (List.mem_singleton.mpr hit)
          change (s.put dst (s.pc + 4#64)).reg r = s.reg r
          by_cases zero : r = 0
          · simp only [zero, Crypto.RISCV64.reg_zero]
          · simp only [Crypto.RISCV64.reg_put, if_neg zero, if_neg test]
        | _ => all_goals exact measure_frame_op _ s r kept
      | _ => all_goals exact measure_frame_op _ s r kept
    | _ => all_goals exact measure_frame_op _ s r kept

theorem encode_frame_rows (rows : List (Nat × Op)) (s : CPU) (r : Reg)
    (kept : ∀ row ∈ rows, r ∉ encodeWrites row.2) :
    (applySites s rows).reg r = s.reg r := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rest ih =>
    exact (ih (row.2.step s) (fun y member => kept y (List.mem_cons_of_mem _ member))).trans
      (encode_frame_op row.2 s r (kept _ List.mem_cons_self))

theorem ControlPath.encode_register_frame {routine : Routine} {base : Addr}
    {s out : CPU} {rows : List (CPU × Op)} (path : ControlPath routine base s rows out)
    (r : Reg) (kept : ∀ row ∈ rows, r ∉ encodeWrites row.2) :
    out.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | cons entered linked tail ih =>
    exact (ih fun row seen => kept row (List.mem_cons_of_mem _ seen)).trans
      (encode_frame_op _ _ r (kept _ List.mem_cons_self))

#print axioms ControlPath.encode_register_frame

end Rlp.RISCV64
