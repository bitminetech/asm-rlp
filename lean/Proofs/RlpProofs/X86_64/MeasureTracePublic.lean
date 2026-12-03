import RlpProofs.X86_64.MeasureTraceShape

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private theorem children_shape_public (base items scratch stack : Val)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (indices : List Nat) (accumulated : Nat) :
    measureChildrenShape base items scratch stack records left indices accumulated =
      measureChildrenShape base items scratch stack records right indices accumulated := by
  induction indices generalizing accumulated with
  | nil => rfl
  | cons i tail ih =>
    have equal : subtreeLength records left i = subtreeLength records right i := by
      simp only [subtreeLength, public_lengths shape]
    simp only [measureChildrenShape, equal, ih]

private theorem record_shape_public (base items data scratch stack : Val)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (index : Nat) (inside : index < records.size) :
    measureRecordShape base items data scratch stack records left index =
      measureRecordShape base items data scratch stack records right index := by
  dsimp only [measureRecordShape, measureRecordAtShape]
  by_cases leaf : (recordAt records index).kind = .bytes
  · rw [if_pos leaf, if_pos leaf]
    by_cases singleton : (recordAt records index).length = 1
    · have member : recordAt records index ∈ records := by
        simpa [recordAt, Array.getElem?_eq_getElem inside] using Array.getElem_mem (xs := records) inside
      have choice : decide (left[(recordAt records index).offset]! < 0x80) =
          decide (right[(recordAt records index).offset]! < 0x80) := by
        exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using shape.2 _ member leaf singleton)
      rw [choice]
    · simp only [measureLeafShape, if_neg singleton]
  · rw [if_neg leaf, if_neg leaf]
    have payload : childSum records left (index + 1) (index + (recordAt records index).items) =
        childSum records right (index + 1) (index + (recordAt records index).items) := by
      have all : subtreeLength records left = subtreeLength records right := by
        funext i
        simp only [subtreeLength, public_lengths shape]
      rw [childSum, childSum, all]
    simp only [measureListShape, payload, children_shape_public base items scratch stack shape]

private theorem reverse_shape_public (base items data scratch stack : Val)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right)
    (cursor : Nat) (bound : cursor ≤ records.size) :
    measureReverseShape base items data scratch stack records left cursor =
      measureReverseShape base items data scratch stack records right cursor := by
  induction cursor with
  | zero => rfl
  | succ i ih =>
    have equal : subtreeLength records left i = subtreeLength records right i := by
      simp only [subtreeLength, public_lengths shape]
    simp only [measureReverseShape, record_shape_public base items data scratch stack shape i (by omega),
      equal, ih (by omega)]

/-- The canonical x86-64 measurement shape, including the bit scan inputs,
depends only on input record structure, public singleton classes and capacity. -/
theorem measure_call_shape_public (base items data scratch stack : Val) (itemOffset dataOffset capacity : Nat)
    {records : Array Record} {left right : ByteArray} (shape : SameEncodingShape records left right) :
    measureCallShape base items data scratch stack itemOffset dataOffset capacity records left =
      measureCallShape base items data scratch stack itemOffset dataOffset capacity records right := by
  unfold measureCallShape
  rw [reverse_shape_public _ _ _ _ _ shape records.size (Nat.le_refl _)]

def Event.restorePublic (stack : Val) (event : Event) : Rlp.Baseline.Event :=
  { event.public with sp := stack }

theorem restorePublic_of_stack {trace : List Event} {stack : Val}
    (constant : ∀ prior ∈ trace.map Event.public, prior.sp = stack) :
    (traceShape trace).map (Event.restorePublic stack) = trace.map Event.public := by
  induction trace with
  | nil => rfl
  | cons event tail ih =>
    have this : event.sp = stack := constant event.public List.mem_cons_self
    have rest := ih (fun ev member => constant ev (List.mem_cons_of_mem _ member))
    have joined : event.normalized.restorePublic stack = event.public := by
      cases event
      simp only [Event.normalized, Event.restorePublic, Event.public] at this ⊢
      rw [← this]
    simp only [traceShape, List.map_cons] at rest ⊢
    rw [joined, rest]

end Rlp.X86_64
