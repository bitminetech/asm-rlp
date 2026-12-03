import RlpProofs.RISCV64.MeasurePreserves
import RlpProofs.RISCV64.MeasureStack

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Rlp.Baseline (Event)

private def decodeWrites (i : Op) : List Reg :=
  match i with
  | .core (.core (.core (.sub d _ _))) => [d]
  | other => measureWrites other

private theorem op_preserves (i : Op) (s : CPU) (r : Reg) (safe : r ∉ decodeWrites i) :
    (i.step s).reg r = s.reg r := by
  unfold decodeWrites at safe
  split at safe
  next d x y =>
    change ((s.advance 4).put d (s.reg x-s.reg y)).reg r = _
    by_cases z : r = (0 : Reg)
    · subst r; rfl
    · have dis : r ≠ d := fun h => safe (List.mem_singleton.mpr h)
      simp only [Crypto.RISCV64.reg_put,if_neg z,if_neg dis,Crypto.RISCV64.reg_advance]
  next => exact measure_frame_op _ _ _ safe

private theorem decode_keeps {off : Nat} {i : Op} (site : Routine.decode.opAt off = some i)
    {r : Reg} (saved : r ∈ 1#5 :: calleeSaved) : r ∉ decodeWrites i := by
  have all : decodeInstructions.all (fun chunk => (decodeChunk chunk).any (fun op =>
    (1#5 :: calleeSaved).all (fun r => decide (r ∉ decodeWrites op)))) = true := by decide +kernel
  obtain ⟨loc⟩ := Routine.site site
  have member : loc.bytes ∈ decodeInstructions := by
    change loc.bytes ∈ Routine.decode.instructions
    exact (congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have checked := List.all_eq_true.mp all loc.bytes member
  rw [loc.decoded] at checked
  exact of_decide_eq_true (List.all_eq_true.mp checked r saved)

theorem ControlPath.decode_saved {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .decode base s rows out) {r : Reg} (kept : r ∈ 1#5 :: calleeSaved) :
    out.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | cons pc site rest ih => exact ih.trans (op_preserves _ _ _ (decode_keeps site kept))

theorem ControlPath.decode_observed_sp {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .decode base s rows out) :
    ∀ e ∈ rows.map (fun row => observation row.2 row.1), e.sp = s.reg 2#5 := by
  induction path with
  | nil => simp
  | @cons before _ _ _ op pc site _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | later
    · rfl
    · exact (ih _ later).trans (op_preserves op before 2#5 (decode_keeps site (by decide)))

end Rlp.RISCV64
