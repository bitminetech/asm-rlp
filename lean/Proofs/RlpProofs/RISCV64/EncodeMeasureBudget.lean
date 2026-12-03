import RlpProofs.RISCV64.EncodeMeasured
import RlpProofs.RISCV64.EncodeRecordLayout
import RlpProofs.WorkBound

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

private theorem repeat_three_length (xs : List α) (n : Nat) :
    ((List.replicate n xs).flatten).length = n * xs.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul]
    omega

private theorem measured_header_events_bound (mode : HeaderLoop) (value : Nat) (fits : value < wordLimit) :
    (mode.eventSites value).length ≤ 30 := by
  unfold HeaderLoop.eventSites
  split
  · change 5 ≤ 30; decide
  · rename_i long
    have nonzero : value ≠ 0 := by omega
    have logarithm : value.log2 < 64 := (Nat.log2_lt nonzero).mpr fits
    simp only [List.length_append,bareSites,List.length_map,List.length_cons,List.length_nil,
      repeat_three_length]
    omega

private theorem measured_leaf_events_bound (row payload : Addr) (length : Nat) (low : Bool)
    (fits : length < wordLimit) :
    (measureLeafEvents row payload length low).length ≤ 40 := by
  have h := measured_header_events_bound .leaf length fits
  have pre : (measureLeafPrefixEvents row payload length low).length ≤ 9 := by
    unfold measureLeafPrefixEvents
    split <;> cases low <;> simp [bareSites]
  unfold measureLeafEvents
  rw [List.length_append]
  split
  · simp only [List.length_nil] <;> omega
  · rw [List.length_append]
    split <;> simp only [List.length_nil,bareSites,List.length_map,List.length_cons] <;> omega

private theorem measured_children_events_bound (items scratch : Addr)
    (records : Array Record) (bytes : ByteArray) (indices : List Nat) (sum : Nat) :
    (measureChildEvents items scratch records bytes indices sum).length ≤ 11 * indices.length + 1 := by
  induction indices generalizing sum with
  | nil => change 1 ≤ 1; decide
  | cons i later ih =>
    unfold measureChildEvents
    simp only [List.length_append,bareSites,List.length_map,List.length_cons,List.length_nil]
    split
    · simp only [List.length_nil]; omega
    · have next := ih (sum + subtreeLength records bytes i)
      simp only [List.length_append,bareSites,List.length_map,List.length_cons,List.length_nil]
      omega

private theorem measured_record_events_bound (items data scratch : Addr)
    (rs : Array Record) (bytes : ByteArray) (i : Nat)
    (rowLength : (recordAt rs i).length < wordLimit) :
    (measureRecordEvents items data scratch rs bytes i).length ≤ 80 + 11 * (childrenOf rs i).length := by
  unfold measureRecordEvents
  rw [List.length_append]
  have select : (measureSelectEvents (items + BitVec.ofNat 64 (32 * i))).length = 7 := rfl
  rw [select]
  cases kind : (recordAt rs i).kind
  · simp only [kind]
    have leaf := measured_leaf_events_bound (items + BitVec.ofNat 64 (32 * i))
      (data + BitVec.ofNat 64 (recordAt rs i).offset) _ (decide (bytes[(recordAt rs i).offset]! < 0x80)) rowLength
    omega
  · simp only [kind,measureListEvents,List.length_append]
    have children := measured_children_events_bound items scratch rs bytes (childrenOf rs i) 0
    split
    · rename_i fit
      have header := measured_header_events_bound .list _ fit
      simp only [bareSites,List.length_map,List.length_cons,List.length_nil]
      omega
    · simp only [bareSites,List.length_map,List.length_cons,List.length_nil]
      omega

private theorem measured_loop_events_bound (items data scratch : Addr)
    (rs : Array Record) (bytes : ByteArray) (n : Nat)
    (lengths : ∀ i < n, (recordAt rs i).length < wordLimit) :
    (measureLoopEvents items data scratch rs bytes n).length ≤ 84 * n + 11 * childIterations rs n + 1 := by
  induction n with
  | zero => change 1 ≤ 1; decide
  | succ n ih =>
    have recordCount := measured_record_events_bound items data scratch rs bytes n (lengths n (by omega))
    rw [measureLoopEvents,List.length_append,childIterations]
    split
    · rw [List.length_append]
      have stores : (measureStoreEvents scratch n).length = 4 := rfl
      have tail := ih (fun i inside => lengths i (by omega))
      omega
    · simp only [List.length_nil]
      omega

theorem encode_measure_budget {p : Placement} {s : CPU} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (measured : EncodeMeasured p s items data scratch out io bo rs bytes) (wf : WellFormed rs bytes) :
    measured.rows.length ≤ 13 + 95 * rs.size := by
  have count := congrArg List.length measured.observed
  simp only [blockObservations,List.length_map] at count
  rw [count]
  have checked (i : Nat) (ok : i < rs.size) : (recordAt rs i).length < wordLimit :=
    (encode_record_fields measured.itemsAt ok).2.2.1.1
  have total := total_child_iterations wf
  have loop := measured_loop_events_bound (items.base + BitVec.ofNat 64 io)
    (data.base + BitVec.ofNat 64 bo) scratch.base rs bytes rs.size checked
  unfold measureCallEvents
  rw [List.length_append]
  have initial : (measurePreludeEvents items.base data.base scratch.base).length = 9 := rfl
  rw [initial]
  split
  · change 9 + 2 ≤ _
    omega
  · simp only [List.length_append,bareSites,List.length_map,List.length_cons,List.length_nil]
    split <;> change 9 + (1 + _ + 2) ≤ _ <;> omega

#print axioms encode_measure_budget

end Rlp.RISCV64
