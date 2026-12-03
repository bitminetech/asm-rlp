import RlpProofs.RISCV64.MeasureTrace

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)

private theorem saved_by_measure {off : Nat} {op : Op}
    (site : Routine.measure.opAt off = some op) {r : Reg} (saved : r ∈ calleeSaved) :
    r ∉ measureWrites op := by
  have image : measureInstructions.all (fun chunk => (decodeChunk chunk).any (fun i =>
      calleeSaved.all (fun r => decide (r ∉ measureWrites i)))) = true := by decide +kernel
  obtain ⟨loc⟩ := Routine.site site
  have member : loc.bytes ∈ measureInstructions := by
    change loc.bytes ∈ Routine.measure.instructions
    exact (congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have preserved := List.all_eq_true.mp image loc.bytes member
  rw [loc.decoded] at preserved
  exact of_decide_eq_true (List.all_eq_true.mp preserved r saved)

theorem ControlPath.measure_saved {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .measure base s rows out) {r : Reg} (saved : r ∈ calleeSaved) :
    out.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | cons pc site rest ih => exact ih.trans (measure_frame_op _ _ _ (saved_by_measure site saved))

#print axioms ControlPath.measure_saved

end Rlp.RISCV64
