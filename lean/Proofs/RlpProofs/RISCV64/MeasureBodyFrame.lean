import RlpProofs.RISCV64.MeasureFrame
import RlpProofs.RISCV64.MeasureLeafValue
import RlpProofs.RISCV64.MeasureList

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Reg)

def fixedMeasureRegs : List Reg := [1,2,3,4,8,9,13,14,15,16,18,19,20,21,22,23,24,25,26,27]

def FixedMeasureRegs (before after : CPU) : Prop :=
  ∀ r ∈ fixedMeasureRegs, after.reg r = before.reg r

theorem FixedMeasureRegs.trans {a b c : CPU} (first : FixedMeasureRegs a b) (last : FixedMeasureRegs b c) :
    FixedMeasureRegs a c := fun r member => (last r member).trans (first r member)

theorem fixed_rows (rows : List (Nat × Op)) (s : CPU)
    (checked : fixedMeasureRegs.all (fun r => rows.all (fun row => decide (r ∉ measureWrites row.2))) = true) :
    FixedMeasureRegs s (rows.foldl (fun st row => row.2.step st) s) := by
  intro r member
  exact measure_frame_rows rows s r (fun row inRows =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r member) row inRows))

theorem header_fixed (h : HeaderLoop) (s : CPU) : FixedMeasureRegs s (h.calculate s) := by
  have prepare : FixedMeasureRegs s (h.prepare s) := by
    change FixedMeasureRegs s ([(0, h.setSize), (0, h.setLimit), (0, h.test)].foldl (fun st row => row.2.step st) s)
    apply fixed_rows
    cases h <;> decide +kernel
  have copy (t : CPU) : FixedMeasureRegs t (h.copy.step t) := by
    change FixedMeasureRegs t ([(0, h.copy)].foldl (fun st row => row.2.step st) t)
    apply fixed_rows
    cases h <;> decide +kernel
  have slide (t : CPU) : FixedMeasureRegs t (h.iteration t) := by
    change FixedMeasureRegs t ([(0,h.shift),(0,h.incr),(0,h.branch)].foldl (fun st row => row.2.step st) t)
    apply fixed_rows
    cases h <;> decide +kernel
  have loops (t : CPU) (n : Nat) : FixedMeasureRegs t (h.iterations t n) := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact ih.trans (slide _)
  unfold HeaderLoop.calculate
  split
  · exact prepare
  · exact (prepare.trans (copy _)).trans (loops _ _)

theorem header_finish_fixed (h : HeaderLoop) (s : CPU) :
    FixedMeasureRegs s (h.addStep (h.calculate s)) := by
  apply (header_fixed h s).trans
  change FixedMeasureRegs (h.calculate s)
    ([(0,h.addLength),(0,h.checkCarry)].foldl (fun st row => row.2.step st) (h.calculate s))
  apply fixed_rows
  cases h <;> decide +kernel

theorem measure_child_scan_frame {base : Crypto.RISCV64.Addr} {s out : CPU} {count : Nat} {over : Bool}
    (scan : ChildScan base s count over out) : FixedMeasureRegs s out := by
  induction scan with
  | done s =>
    change FixedMeasureRegs s ([(0,measureChildGuard)].foldl (fun st row => row.2.step st) s)
    exact fixed_rows _ _ (by decide +kernel)
  | overflow s =>
    exact fixed_rows _ _ (by decide +kernel)
  | @step s out count over pc back tail ih =>
    exact (show FixedMeasureRegs s (runMeasureChild s) from fixed_rows _ _ (by decide +kernel)).trans ih

theorem measure_list_fixed {base : Crypto.RISCV64.Addr} (s out : CPU) (count : Nat) (over : Bool)
    (scan : ChildScan base (runMeasureListSetup s) count over out) :
    FixedMeasureRegs s (if over then out else finishMeasureList out) := by
  have prepared : FixedMeasureRegs s (runMeasureListSetup s) := fixed_rows _ _ (by decide +kernel)
  have kept := prepared.trans (measure_child_scan_frame scan)
  cases over
  · exact kept.trans (header_finish_fixed .list out)
  · exact kept

theorem measure_leaf_fixed (s : CPU) (single low : Bool) :
    FixedMeasureRegs s (runMeasureLeaf s single low) := by
  unfold runMeasureLeaf
  split
  · exact fixed_rows _ _ (by decide +kernel)
  · rename_i rest
    let source := if single then runLeafIfSingle s else runLeafIfMultiple s
    let sized := HeaderLoop.leaf.addStep (HeaderLoop.leaf.calculate source)
    have init : FixedMeasureRegs s source := by
      unfold source
      split <;> exact fixed_rows _ _ (by decide +kernel)
    have done := init.trans (header_finish_fixed .leaf source)
    change FixedMeasureRegs s (if sized.pc == s.pc + 0x9a#64 then sized else measureStoreJump.step sized)
    split
    · exact done
    · exact done.trans (fixed_rows [(0,measureStoreJump)] _ (by decide +kernel))

end Rlp.RISCV64
