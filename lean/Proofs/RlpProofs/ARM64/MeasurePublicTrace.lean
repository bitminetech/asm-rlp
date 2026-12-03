import RlpProofs.ARM64.MeasureBaselineFields
import RlpProofs.ARM64.Expected

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority Preserves)

private theorem measure_children_public (base sp items scratch : Addr) (start : Nat)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (indices : List Nat) (sum : Nat) :
    measureChildrenEvents base sp items scratch start records left indices sum =
      measureChildrenEvents base sp items scratch start records right indices sum := by
  induction indices generalizing sum with
  | nil => rfl
  | cons i rest ih =>
    have same : subtreeLength records left i = subtreeLength records right i := by
      simp only [subtreeLength, public_lengths shape]
    simp only [measureChildrenEvents, same, ih]

private theorem measure_record_public (base sp items data scratch : Addr) (start index : Nat)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (inside : index < records.size) :
    measureRecordEvents base sp items data scratch start index records left =
      measureRecordEvents base sp items data scratch start index records right := by
  dsimp only [measureRecordEvents]
  cases kind : (recordAt records index).kind with
  | bytes =>
    simp only [kind]
    by_cases singleton : (recordAt records index).length = 1
    · have member : recordAt records index ∈ records := by
        simpa [recordAt, Array.getElem?_eq_getElem inside] using Array.getElem_mem (xs := records) inside
      have low := shape.2 _ member kind singleton
      have eq : decide (left[(recordAt records index).offset]! < 0x80) =
          decide (right[(recordAt records index).offset]! < 0x80) := by
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact low)
      rw [eq]
    · simp [measureByteLengthEvents, singleton]
  | list =>
    simp only [kind, measureListLengthEvents, measure_children_public base sp items scratch start shape]
    have same : childSum records left (index+1) (index+(recordAt records index).items) =
        childSum records right (index+1) (index+(recordAt records index).items) := by
      have all : subtreeLength records left = subtreeLength records right := by
        funext j
        simp only [subtreeLength, public_lengths shape]
      rw [childSum, childSum, all]
    rw [same]

private theorem measure_loop_public (base sp items data scratch : Addr) (start n : Nat)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (bound : n ≤ records.size) :
    measureLoopEvents base sp items data scratch start records left n =
      measureLoopEvents base sp items data scratch start records right n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := measure_record_public base sp items data scratch start n shape (by omega)
    have measured : subtreeLength records left n = subtreeLength records right n := by
      simp only [subtreeLength, public_lengths shape]
    simp only [measureLoopEvents, eq, measured, ih (by omega)]

private theorem measure_call_events_public (base sp : Addr) (items data scratch : Region)
    (itemsOffset dataOffset : Nat) {records : Array Record} {left right : ByteArray}
    (shape : SameEncodingShape records left right) :
    measureCallEvents base sp items data scratch itemsOffset dataOffset records left =
      measureCallEvents base sp items data scratch itemsOffset dataOffset records right := by
  unfold measureCallEvents
  rw [measure_loop_public base sp items.base (data.base + BitVec.ofNat 64 dataOffset) scratch.base
    itemsOffset records.size shape (Nat.le_refl _)]

/-- Both native runs emit the same linked instruction and byte-address
observations, including the actual CLZ timing operands. -/
theorem measure_public_trace_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .measure c p a s →
    Rlp.Baseline.Entry target .measure d p a u → c.samePublic d →
    Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
    target.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d p a s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  have status := measure_public_status left right same keepLeft keepRight runX runY
  refine ⟨?_, status⟩
  obtain ⟨items, data, scratch, itemsOffset, dataOffset, records, leftBytes, rfl⟩ := measure_call left.1
  obtain ⟨items', data', scratch', itemsOffset', dataOffset', records', rightBytes, rfl⟩ := measure_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨finalX, traceX, scheduledX, _, _, _, _, _, _, _, _, _, _, _, _, _, canonicalX⟩ :=
    measure_scheduled_result left keepLeft
  obtain ⟨finalY, traceY, scheduledY, _, _, _, _, _, _, _, _, _, _, _, _, _, canonicalY⟩ :=
    measure_scheduled_result right keepRight
  have sameX : tx = traceX := congrArg Prod.snd (Option.some.inj (runX.symm.trans scheduledX))
  have sameY : ty = traceY := congrArg Prod.snd (Option.some.inj (runY.symm.trans scheduledY))
  have leftNative : NativeEntry (.measure items data scratch itemsOffset dataOffset records leftBytes) p a s :=
    left.2.2.2.2
  have rightNative : NativeEntry (.measure items data scratch itemsOffset dataOffset records rightBytes) p a u :=
    right.2.2.2.2
  rw [sameX, sameY, canonicalX, canonicalY, leftNative.stackTop, rightNative.stackTop]
  exact measure_call_events_public _ _ _ _ _ _ _ shape

theorem rlp_measure.equal : Expected.rlp_measure :=
  ⟨measure_execution_field, measure_frame_field, measure_public_trace_field, measure_public_output_field⟩

end Rlp.ARM64
