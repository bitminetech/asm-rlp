import RlpProofs.RISCV64.EncodeSizeTail

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Rlp.Baseline (Event)

private theorem positionRows_saved {s : CPU} {sites : List (Nat × Op)} {r : Reg}
    (avoids : ∀ row ∈ sites, r ∉ measureWrites row.2) :
    ∀ row ∈ positionRows s sites, row.1.reg r = s.reg r := by
  induction sites generalizing s with
  | nil => simp [positionRows]
  | cons item sites ih =>
    intro row seen
    rcases List.mem_cons.mp seen with h | h
    · rw [h]
    · exact (ih (fun item seen => avoids item (List.mem_cons_of_mem _ seen)) row h).trans
        (measure_frame_op item.2 s r (avoids item List.mem_cons_self))

theorem EncodeSizeTailForm.stack_at {s : CPU} {enough : Prop} {mode : EncodeSizeMode}
    {rows : List (CPU × Op)} (form : EncodeSizeTailForm s enough mode rows) :
    ∀ event ∈ rows.map (fun row => observation row.2 row.1), event.sp = s.reg 2#5 := by
  have noGuard : (2#5 : Reg) ∉ measureWrites encodeSizeGuard := by decide
  have noCapacity : ∀ row ∈ encodeSizeCapacity, (2#5 : Reg) ∉ measureWrites row.2 := by
    have checked : encodeSizeCapacity.all (fun row => decide ((2#5 : Reg) ∉ measureWrites row.2)) = true := by decide
    exact fun row seen => of_decide_eq_true (List.all_eq_true.mp checked row seen)
  have capRows : ∀ row ∈ encodeSizeTailLoadRows s, row.1.reg 2#5 = s.reg 2#5 := by
    intro row seen
    simp only [encodeSizeTailLoadRows, List.singleton_append, List.mem_cons] at seen
    rcases seen with rfl | later
    · rfl
    · exact (positionRows_saved noCapacity row later).trans (measure_frame_op _ _ _ noGuard)
  have checkedSP : (encodeSizeTailChecked s).reg 2#5 = s.reg 2#5 := by
    apply Eq.trans _ (measure_frame_op _ _ _ noGuard)
    exact measure_frame_rows _ _ _ noCapacity
  intro event member
  obtain ⟨row, seen, rfl⟩ := List.mem_map.mp member
  change row.1.reg 2#5 = s.reg 2#5
  cases form with
  | forward =>
    obtain rfl := List.mem_singleton.mp seen
    rfl
  | overflow enough =>
    rcases List.mem_append.mp seen with checked | finish
    · exact capRows row checked
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at finish
      rcases finish with rfl | rfl
      · exact checkedSP
      · exact (measure_frame_op encodeSizeOverflowStatus _ _ (by decide)).trans checkedSP
  | store enough =>
    rcases List.mem_append.mp seen with checked | finish
    · exact capRows row checked
    · obtain rfl := List.mem_singleton.mp finish
      exact checkedSP

#print axioms EncodeSizeTailForm.stack_at

end Rlp.RISCV64
