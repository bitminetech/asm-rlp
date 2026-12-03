import RlpProofs.RISCV64.EncodeLeafLoad
import RlpProofs.RISCV64.EncodeListLoad
import RlpProofs.RISCV64.EncodeDispatch
import RlpProofs.RISCV64.EncodeFetchOnly

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Rlp.Baseline (Placement)
open Rlp.Layout (Call)

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

theorem encode_leaf_load_operands (s : CPU) {c : Call} {p : Placement}
    (offset : AccessAuthorized c p (.read (s.reg 13#5 + 8#64) .double))
    (length : AccessAuthorized c p (.read (s.reg 13#5 + 16#64) .double)) :
    AuthorizedRows c p (positionRows s encodeLeafLoad) := by
  let loadLength := encodeLeafLoad[0].2
  let loadOffset := encodeLeafLoad[1].2
  let first := loadLength.step s
  let second := loadOffset.step first
  have firstScope : AuthorizedRows c p [(s,loadLength)] := by
    intro row seen a used
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [.fetch s.pc 2,.read (s.reg 13#5 + 16#64) .double] at used
    rcases List.mem_cons.mp used with rfl | other
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp other
      exact length
  have next : first.reg 13#5 = s.reg 13#5 := encode_frame_op loadLength s _ (by decide)
  have secondScope : AuthorizedRows c p [(first,loadOffset)] := by
    intro row seen a used
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [.fetch first.pc 2,.read (first.reg 13#5 + 8#64) .double] at used
    rcases List.mem_cons.mp used with rfl | other
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp other
      rw [next]
      exact offset
  have tail := encoder_fetch_rows (c := c) (p := p) second (encodeLeafLoad.drop 2) rfl
  exact firstScope.append (secondScope.append tail)

theorem encode_singleton_check_operands (s : CPU) {c : Call} {p : Placement}
    (input : AccessAuthorized c p (.read (s.reg 15#5) .byte)) :
    AuthorizedRows c p (positionRows s encodeSingletonCheck) := by
  let load := encodeSingletonCheck[0].2
  have read : AuthorizedRows c p [(s,load)] := by
    intro row seen a used
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [.fetch s.pc 4,.read (s.reg 15#5 + 0#64) .byte] at used
    rcases List.mem_cons.mp used with rfl | other
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp other
      simpa only [BitVec.add_zero] using input
  exact read.append (encoder_fetch_rows (load.step s) (encodeSingletonCheck.drop 1) rfl)

theorem encode_leaf_load_frame (s : CPU) (r : Reg) (stable : r ∉ [14#5,15#5]) :
    (applySites s encodeLeafLoad).reg r = s.reg r := by
  apply encode_frame_rows
  have check : encodeLeafLoad.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j ∈ [14#5,15#5]))) = true := by decide
  intro row seen altered
  exact stable (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row seen) r altered))

theorem encode_singleton_check_frame (s : CPU) (r : Reg) (stable : r ∉ [5#5,6#5]) :
    (applySites s encodeSingletonCheck).reg r = s.reg r := by
  apply encode_frame_rows
  have check : encodeSingletonCheck.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j ∈ [5#5,6#5]))) = true := by decide
  intro row seen altered
  exact stable (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row seen) r altered))

#print axioms encode_leaf_load_operands
#print axioms encode_singleton_check_operands

end Rlp.RISCV64
