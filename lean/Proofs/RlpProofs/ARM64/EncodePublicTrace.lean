import RlpProofs.ARM64.EncodeScheduled
import RlpProofs.ARM64.EncodePublicCursor
import RlpProofs.ARM64.MeasurePublicTrace

namespace Rlp.ARM64

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open Rlp.Layout Rlp.Reference
open Crypto.Baseline (Region)

private theorem totalsPublic {records : Array Record} {left right : ByteArray}
    (same : SameEncodingShape records left right) :
    subtreeLength records left = subtreeLength records right := by
  funext i
  simp only [subtreeLength, public_lengths same]

/-- At a public record index both calls use the same operand addresses,
header widths and number of copy instructions. -/
theorem encode_record_events_public (base sp : Addr) (items data scratch out : Region)
    (itemsOffset dataOffset : Nat) {records : Array Record} {left right : ByteArray}
    (same : SameEncodingShape records left right) (validA : WellFormed records left)
    (validB : WellFormed records right) (fits : subtreeLength records left 0 < wordLimit)
    (i : Nat) (inside : i < records.size) :
    encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records left i =
      encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records right i := by
  have cursor := encode_cursor_public same validA validB fits (n := i) (by omega)
  simp only [encodeRecordEvents, cursor]
  have member : recordAt records i ∈ records := by
    simpa only [recordAt, Array.getElem?_eq_getElem inside] using Array.getElem_mem (xs := records) inside
  cases kind : (recordAt records i).kind with
  | list =>
    simp only [encodeRecordBodyEvents, kind, totalsPublic same]
  | bytes =>
    simp only [encodeRecordBodyEvents, kind]
    by_cases unit : (recordAt records i).length = 1
    · have low := same.2 _ member kind unit
      by_cases below : left[(recordAt records i).offset]! < 0x80
      · have other := low.mp below
        simp [encodeByteRecordEvents, encodeBytesAtSelectionEvents, encodeByteSelectionEvents,
          encodeByteRoute, unit, below, other]
      · have other : ¬right[(recordAt records i).offset]! < 0x80 := fun h => below (low.mpr h)
        simp [encodeByteRecordEvents, encodeBytesAtSelectionEvents, encodeByteSelectionEvents,
          encodeByteRoute, unit, below, other]
    · simp [encodeByteRecordEvents, encodeBytesAtSelectionEvents, encodeByteSelectionEvents, encodeByteRoute, unit]

theorem encode_events_public (base sp frame : Addr) (items data scratch out : Region)
    (itemsOffset dataOffset : Nat) {records : Array Record} {left right : ByteArray}
    (same : SameEncodingShape records left right)
    (validA : WellFormed records left) (validB : WellFormed records right) :
    encodeEvents base sp frame items data scratch out itemsOffset dataOffset records left =
      encodeEvents base sp frame items data scratch out itemsOffset dataOffset records right := by
  have totals := totalsPublic same
  have gate : EncodeAdmittedBySize records left scratch.bytes out.bytes ↔
      EncodeAdmittedBySize records right scratch.bytes out.bytes := by
    unfold EncodeAdmittedBySize
    rw [totals]
  simp only [encodeEvents, measure_call_events_public base frame items data scratch itemsOffset dataOffset same,
    encodeBodyEvents]
  by_cases admitted : EncodeAdmittedBySize records left scratch.bytes out.bytes
  · rw [if_pos admitted, if_pos (gate.mp admitted)]
    simp only [encodeSuccessEvents, encodeForwardEvents]
    have plans :
        (List.range' 0 records.size).flatMap
          (encodeRecordEvents base frame items data scratch out itemsOffset dataOffset records left) =
        (List.range' 0 records.size).flatMap
          (encodeRecordEvents base frame items data scratch out itemsOffset dataOffset records right) := by
      have congruence (indices : List Nat) (within : ∀ i ∈ indices, i < records.size) :
          indices.flatMap (encodeRecordEvents base frame items data scratch out itemsOffset dataOffset records left) =
          indices.flatMap (encodeRecordEvents base frame items data scratch out itemsOffset dataOffset records right) := by
        induction indices with
        | nil => rfl
        | cons i tail ih =>
          rw [List.flatMap_cons, List.flatMap_cons,
            encode_record_events_public base frame items data scratch out itemsOffset dataOffset same validA validB
              (by have h := admitted.2.1; omega) i (within i List.mem_cons_self)]
          rw [ih (fun j h => within j (List.mem_cons_of_mem i h))]
      apply congruence
      intro i hi
      have bounds := List.mem_range'.mp hi
      omega
    rw [plans]
  · rw [if_neg admitted, if_neg (fun h => admitted (gate.mpr h))]
    simp only [encodeRefusalEvents, totals]

end Rlp.ARM64
