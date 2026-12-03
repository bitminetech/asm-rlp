import RlpProofs.RISCV64.DecodeScanGrants
import RlpProofs.RISCV64.DecodeSetupGrants
import RlpProofs.RISCV64.DecodeBodyTrace

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region Authority)
open Rlp.Baseline (Placement Event)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem decode_trace_grants {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {auth : Authority} {initial : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth initial) (e : DecodeExit) :
    DecodeGrants (.decode encoded items off input) p []
      (decodeBodyTrace p.code.base encoded items off input ++ decodeExitTrace p.code.base e) := by
  apply DecodeGrants.append
  · unfold decodeBodyTrace
    by_cases nil : input.size = 0
    · rw [if_pos nil]; exact decode_setup_block_grants .input _ [] entry
    · rw [if_neg nil]
      apply DecodeGrants.append (decode_setup_grants _ [] entry)
      obtain ⟨_,owned⟩ := decode_caller_wire entry
      exact decode_scan_grants _ _ input items (decode_output_loan entry) (fun j hj => ⟨(owned j hj).1,(owned j hj).2.2⟩)
        0 input.size (Nat.le_refl _) (Nat.zero_le _) [] 0 true trivial (Nat.zero_le _) (fun eq => False.elim (nil eq.symm))
        (by simp) [] (by intro i h; omega)
  · apply decode_bare_grants
    rfl

theorem decode_history_stripped {c p prior} (events : List Event) (cert : ReadsAfterWrites c p prior (events.map stripEvent)) :
    ReadsAfterWrites c p prior events := by
  induction events generalizing prior with
  | nil => trivial
  | cons e rest ih => exact ⟨cert.1,ih cert.2⟩

theorem decode_complete_shape {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {auth : Authority} {initial : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth initial) {s : CPU} {e : DecodeExit}
    (pc : s.pc = decodeAt p.code.base e.offset) (value : DecodeNativeResult items (rlp_decode input items.bytes) s e) :
    let all := decodeBodyRows initial.cpu input items ++ [(s,e.resultInstruction),(e.resultInstruction.step s,measureRet)]
    blockObservations all = decodePublicEvents p.code.base encoded items off input ∧
      AuthorizedRows (.decode encoded items off input) p all ∧ ReadsAfterWrites (.decode encoded items off input) p []
        (all.map (fun r => observation r.2 r.1)) := by
  let all := decodeBodyRows initial.cpu input items ++ [(s,e.resultInstruction),(e.resultInstruction.step s,measureRet)]
  have shape : blockObservations all = decodeBodyTrace p.code.base encoded items off input ++ decodeExitTrace p.code.base e := by
    simpa only [all,blockObservations,List.map_append] using congrArg₂ List.append (decode_body_events entry) (decode_exit_events s e pc)
  have allowed := decode_trace_grants entry e
  rw [←shape] at allowed
  refine ⟨?_,authorized_of_event_loans allowed.loans,decode_history_stripped _ ?_⟩
  · simpa only [decodePublicEvents,←decode_exit_unique value] using shape
  · simpa only [List.map_map,Function.comp_def,blockObservations] using decode_prior_reads allowed

end Rlp.RISCV64
