import RlpProofs.RISCV64.EncodeBodyResult
import RlpProofs.RISCV64.EncodePublicCursor

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region)
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (isSingleLowByte)

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

private theorem public_low_byte {rs : Array Record} {left right : ByteArray}
    (wfL : WellFormed rs left) (wfR : WellFormed rs right)
    (same : SameEncodingShape rs left right) {i : Nat} (inside : i < rs.size)
    (kind : (recordAt rs i).kind = .bytes) :
    let r := recordAt rs i
    isSingleLowByte (left.extract r.offset (r.offset + r.length)) =
      isSingleLowByte (right.extract r.offset (r.offset + r.length)) := by
  let r := recordAt rs i
  have hL := (wfL.record i inside).2.2
  have hR := (wfR.record i inside).2.2
  rw [kind] at hL hR
  have wl : r.offset + r.length ≤ left.size := hL.2
  have wr : r.offset + r.length ≤ right.size := hR.2
  have ml : r ∈ rs := by
    simpa [r,recordAt,Array.getElem?_eq_getElem inside] using Array.getElem_mem (xs := rs) inside
  have sl : (left.extract r.offset (r.offset + r.length)).size = r.length := encode_slice_size wl
  have sr : (right.extract r.offset (r.offset + r.length)).size = r.length := encode_slice_size wr
  change isSingleLowByte (left.extract r.offset (r.offset + r.length)) =
    isSingleLowByte (right.extract r.offset (r.offset + r.length))
  by_cases one : r.length = 1
  · have ol := sl.trans one
    have or := sr.trans one
    unfold isSingleLowByte
    rw [dif_pos ol,dif_pos or]
    have lows := same.2 r ml kind one
    simp only [getElem!_pos left r.offset (by omega : r.offset < left.size),
      getElem!_pos right r.offset (by omega : r.offset < right.size)] at lows
    simp only [ByteArray.getElem_extract,Nat.add_zero]
    by_cases below : left[r.offset]'(by omega) < 0x80
    · simp only [decide_eq_true below,decide_eq_true (lows.mp below)]
    · have notRight := fun h => below (lows.mpr h)
      simp only [decide_eq_false below,decide_eq_false notRight]
  · simp only [isSingleLowByte,dif_neg (fun h => one (sl.symm.trans h)),
      dif_neg (fun h => one (sr.symm.trans h))]

theorem encode_record_trace_model_public (items data scratch dest : Addr)
    {rs : Array Record} {left right : ByteArray} (wfL : WellFormed rs left) (wfR : WellFormed rs right)
    (same : SameEncodingShape rs left right) {i : Nat} (inside : i < rs.size) :
    encodeRecordTraceSites items data scratch dest rs left i =
      encodeRecordTraceSites items data scratch dest rs right i := by
  have lengthsEq : subtreeLength rs left = subtreeLength rs right :=
    funext (fun j => by simp only [subtreeLength,public_lengths same])
  cases kind : (recordAt rs i).kind with
  | bytes => simp only [encodeRecordTraceSites,kind,public_low_byte wfL wfR same inside kind]
  | list => simp only [encodeRecordTraceSites,kind,lengthsEq]

private theorem traversal_public {left right : Nat → List MeasureEventSite} {limit : Nat}
    (step : ∀ i < limit, left i = right i) (i n : Nat) (bound : i + n ≤ limit) :
    encodeTraversalTraceSites left i n = encodeTraversalTraceSites right i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    exact congrArg₂ List.append (step i (by omega)) (ih (i+1) (by omega))

theorem encode_forward_trace_model_public
    (items data scratch out : Region) (io bo : Nat)
    {rs : Array Record} {left right : ByteArray} (wfL : WellFormed rs left) (wfR : WellFormed rs right)
    (same : SameEncodingShape rs left right) (fit : ∀ i < rs.size, subtreeLength rs left i < wordLimit) :
    encodeForwardTraceSites items data scratch out io bo rs left =
      encodeForwardTraceSites items data scratch out io bo rs right := by
  have step (i : Nat) (inside : i < rs.size) : encodeIterationTraceSites items data scratch out io bo rs left i =
      encodeIterationTraceSites items data scratch out io bo rs right i := by
    have pointer : encodeCursor out rs left i = encodeCursor out rs right i := by
      unfold encodeCursor
      have extent := encode_public_prefix_size (start := 0) (count := i) wfL wfR same (by omega) fit
      rw [extent]
    rw [encodeIterationTraceSites,encodeIterationTraceSites,pointer,
      encode_record_trace_model_public _ _ _ _ wfL wfR same inside]
  exact congrArg (· ++ encoderTerminalTraceSites) (traversal_public step 0 rs.size (by omega))

theorem encode_body_trace_model_public
    (items data scratch out : Region) (io bo : Nat)
    {rs : Array Record} {left right : ByteArray} (wfL : WellFormed rs left) (wfR : WellFormed rs right)
    (same : SameEncodingShape rs left right) :
    encodeBodyTraceSites items data scratch out io bo rs left =
      encodeBodyTraceSites items data scratch out io bo rs right := by
  have lengthsEq : subtreeLength rs left 0 = subtreeLength rs right 0 := by
    simp only [subtreeLength,public_lengths same]
  have sizing := public_measure same scratch.bytes
  have body := public_encode_observation same wfL wfR scratch.bytes out.bytes
  have gate : encodeGateTraceSites scratch out rs left = encodeGateTraceSites scratch out rs right := by
    unfold encodeGateTraceSites
    rw [sizing,lengthsEq]
  unfold encodeBodyTraceSites
  rw [gate]
  cases leftResult : rlp_encode rs left scratch.bytes out.bytes with
  | error err =>
    rw [leftResult] at body
    cases rightResult : rlp_encode rs right scratch.bytes out.bytes with
    | error other => rfl
    | ok other => simp only [rightResult,Except.map] at body; cases body
  | ok payload =>
    rw [leftResult] at body
    cases rightResult : rlp_encode rs right scratch.bytes out.bytes with
    | error err => simp only [rightResult,Except.map] at body; cases body
    | ok other =>
      have formula := encode_result_from_admission wfL scratch.bytes out.bytes
      have fit : ∀ i < rs.size, subtreeLength rs left i < wordLimit := by
        cases sizingResult : rlp_measure rs left scratch.bytes with
        | error err => rw [leftResult,sizingResult] at formula; cases formula
        | ok computed => exact (encode_measure_success_shape wfL sizingResult).2.1
      rw [encode_forward_trace_model_public items data scratch out io bo wfL wfR same fit]

#print axioms encode_body_trace_model_public

end Rlp.RISCV64
