import RlpProofs.RISCV64.EncodeForwardReadTrace
import RlpProofs.RISCV64.EncodeBodyResult

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region Memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem bare_trace_reads (offs : List Nat) :
    (bareSites offs).flatMap MeasureEventSite.reads = [] :=
  List.flatMap_eq_nil_iff.mpr (encoder_bare_sites_no_reads offs)

private theorem admission_reads (scratch out : Addr) (root capacity : Nat)
    {a : Addr} (found : a ∈ (encoderAdmissionEvents scratch out root capacity).flatMap
      MeasureEventSite.reads) :
    a ∈ addressSpan (scratch + 8#64) 8 ∨ a ∈ addressSpan out 8 := by
  unfold encoderAdmissionEvents at found
  by_cases wraps : wordLimit ≤ root + 24
  · simp only [if_pos wraps,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      bare_trace_reads,List.nil_append,List.append_nil,readSite] at found
    exact Or.inl found
  · by_cases tiny : capacity < 24
    · simp only [if_neg wraps,if_pos tiny,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        bare_trace_reads,List.nil_append,List.append_nil,readSite,List.mem_append] at found
      exact found
    · by_cases short : capacity < 24 + root
      · simp only [if_neg wraps,if_neg tiny,if_pos short,List.flatMap_append,List.flatMap_cons,
          List.flatMap_nil,bare_trace_reads,List.nil_append,List.append_nil,readSite,List.mem_append] at found
        exact found
      · simp only [if_neg wraps,if_neg tiny,if_neg short,List.flatMap_append,List.flatMap_cons,
          List.flatMap_nil,bare_trace_reads,List.nil_append,List.append_nil,readSite,List.mem_append] at found
        exact found

private theorem output_capacity_header {m : Memory} {out : Region} {a : Addr}
    (sized : Sized m out) (present : a ∈ addressSpan out.base 8) :
    (Region.mk out.base 8).Contains a := by
  obtain ⟨j,small,rfl⟩ := List.mem_map.mp present
  have valid : (Region.mk out.base 8).Valid := by
    have room := sized.2.2.1
    have limit := sized.1
    change out.base.toNat + out.bytes ≤ 2^64 at limit
    change out.base.toNat + 8 ≤ 2^64
    omega
  exact caller_region_contains_offset _ valid j (List.mem_range.mp small)

theorem encode_body_trace_history {m : Memory} {p : Placement}
    {items data scratch out : Region} {io bo : Nat}
    {rs : Array Record} {bytes : ByteArray} {rows : List (CPU × Op)}
    (table : ItemsAt m items io rs) (wire : ByteListAt m data bo bytes) (sized : Sized m out)
    (wf : WellFormed rs bytes)
    (actual : blockObservations rows = (encodeBodyTraceSites items data scratch out io bo rs bytes).map
      (MeasureEventSite.atBase (Routine.encode.address p.code.base))) :
    EncoderReads (.encode items data scratch out io bo rs bytes) p
      (fun a => ∃ lengths, rlp_measure rs bytes scratch.bytes = .ok lengths ∧
        writtenSlotRange scratch.base 0 rs.size a) rows := by
  apply EncoderReads.from_blocks actual
  intro site member a touched
  let call := Call.encode items data scratch out io bo rs bytes
  have relevant : a ∈ (encodeBodyTraceSites items data scratch out io bo rs bytes).flatMap
      MeasureEventSite.reads := List.mem_flatMap.mpr ⟨site,member,touched⟩
  have rule := encode_result_from_admission wf scratch.bytes out.bytes
  unfold encodeBodyTraceSites at relevant
  rw [List.flatMap_append,List.mem_append] at relevant
  rcases relevant with gate | rest
  · unfold encodeGateTraceSites at gate
    cases measured : rlp_measure rs bytes scratch.bytes with
    | error err =>
      simp only [measured,bare_trace_reads,List.not_mem_nil] at gate
    | ok lengths =>
      rw [measured] at gate
      rcases admission_reads _ _ _ _ gate with root | cap
      · obtain ⟨j,bound,rfl⟩ := List.mem_map.mp root
        right; right; right
        refine ⟨lengths,rfl,0,by omega,wf.nonempty,j,List.mem_range.mp bound,?_⟩
        rw [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
      · exact Or.inr (Or.inl (Or.inr (output_capacity_header sized cap)))
  · cases result : rlp_encode rs bytes scratch.bytes out.bytes with
    | error err =>
      simp only [result,List.flatMap_nil,List.not_mem_nil] at rest
    | ok payload =>
      rw [result,List.flatMap_append,List.mem_append] at rest
      rcases rest with setup | forward
      · exact Or.inl (encoder_setup_trace_input table wire setup)
      · have measured : ∃ lengths, rlp_measure rs bytes scratch.bytes = .ok lengths := by
          cases step : rlp_measure rs bytes scratch.bytes with
          | error err => rw [result,step] at rule; cases rule
          | ok lengths => exact ⟨lengths,rfl⟩
        rcases encode_forward_trace_readable table wire wf forward with input | computed
        · exact Or.inl input
        · obtain ⟨lengths,good⟩ := measured
          exact Or.inr (Or.inr (Or.inr ⟨lengths,good,computed⟩))

#print axioms encode_body_trace_history

end Rlp.RISCV64
