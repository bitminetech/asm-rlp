import RlpProofs.RISCV64.EncodeLongLead
import RlpProofs.RISCV64.EncodeDigitsBE
import RlpProofs.RISCV64.EncodeRegisterFrame

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)

theorem EncodeDigitStream.marker_frame (stream : EncodeDigitStream) (s : CPU) (r : Reg)
    (kept : r ∉ [5#5,10#5,stream.shiftRegister]) :
    (applySites s stream.markerSites).reg r = s.reg r := by
  apply encode_frame_rows
  have fixed : stream.markerSites.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j ∈ [5#5,10#5,stream.shiftRegister]))) = true := by
    cases stream <;> decide
  intro row seen wrote
  exact kept (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fixed row seen) r wrote))

theorem EncodeDigitStream.unit_frame (stream : EncodeDigitStream) (s : CPU) (r : Reg)
    (kept : r ∉ [5#5,10#5,stream.shiftRegister]) :
    (stream.runUnit s).reg r = s.reg r := by
  change (applySites s stream.sites).reg r = s.reg r
  apply encode_frame_rows
  have fixed : stream.sites.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j ∈ [5#5,10#5,stream.shiftRegister]))) = true := by
    cases stream <;> decide
  intro row seen wrote
  exact kept (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fixed row seen) r wrote))

theorem EncodeDigitStream.loop_frame (stream : EncodeDigitStream) (n : Nat) (s : CPU) (r : Reg)
    (kept : r ∉ [5#5,10#5,stream.shiftRegister]) :
    (stream.run n s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (stream.runUnit s)).trans (stream.unit_frame s r kept)

#print axioms EncodeDigitStream.loop_frame

end Rlp.RISCV64
