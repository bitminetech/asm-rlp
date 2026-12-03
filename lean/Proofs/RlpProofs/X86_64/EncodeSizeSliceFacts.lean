import RlpProofs.X86_64.EncodeSizeHistory
import RlpProofs.X86_64.EncodeSizeSiteSpec
import RlpProofs.X86_64.EncodeSizeStackTrace

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

structure EncodeSizeTraceFacts (call : Call) (place : Placement) (trace : List Event) : Prop where
  realized : TraceInitialized (entryReadable call place) (fun _ => False) trace
  sites : ∀ e ∈ trace, SizeEventSite place.code.base e
  stack : StackTrace place.stack (trace.map Event.public)

theorem encode_size_slice_facts
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu} {inner rest : List Event}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before)
    (innerTrace : inner = (measureCallShape place.code.base items.base data.base scratch.base
      (before.regs.get .rsp - 32) itemOffset dataOffset scratch.bytes records bytes).map
        (stackEvent (before.regs.get .rsp - 32)))
    (inv : TraceInitialized
      (entryReadable (.measure items data scratch itemOffset dataOffset records bytes) (encodeSizeMeasurePlace place))
      (fun _ => False) inner)
    (sites : ∀ e ∈ inner, MeasureEventSite place.code.base e)
    (suffixHistory : ∀ a ∈ traceReads rest,
      entryReadable (.encodeSize items data scratch output itemOffset dataOffset records bytes) place a ∨
      a ∈ traceWrites (encodeSizePrologueTrace place.code.base (before.regs.get .rsp)) ∨
      a ∈ traceWrites inner)
    (suffixSites : ∀ e ∈ rest, SizeEventSite place.code.base e)
    (suffixStack : StackTrace place.stack (rest.map Event.public)) :
    EncodeSizeTraceFacts (.encodeSize items data scratch output itemOffset dataOffset records bytes) place
      (encodeSizePrologueTrace place.code.base (before.regs.get .rsp) ++ (inner ++ rest)) := by
  refine ⟨encode_size_history entry inv suffixHistory, encode_size_combined_sites sites suffixSites, ?_⟩
  have stackEntry := encode_size_stack_pointer entry
  have atInner : before.regs.get .rsp - 32 = place.stack.base := by
    rw [stackEntry, BitVec.add_sub_cancel]
  have allInner (e : Event) (seen : e ∈ inner) : e.sp = place.stack.base := by
    rw [innerTrace] at seen
    obtain ⟨ev, _, observed⟩ := List.mem_map.mp seen
    rw [← observed]
    exact atInner
  have notEmpty : inner ≠ [] := by
    rw [innerTrace]
    simp [measureCallShape, measurePreludeShape]
  cases inner with
  | nil => contradiction
  | cons first later =>
    have stack : StackTrace place.stack (((first :: later) ++ rest).map Event.public) := by
      rw [List.map_append]
      apply stack_trace_middle _ suffixStack
      intro e member
      obtain ⟨raw, occurs, eq⟩ := List.mem_map.mp member
      rw [← eq]
      exact allInner raw occurs
    rw [stackEntry]
    exact wrapper_prologue_stack _ entry.2.2.2.1 entry.2.2.1.2.1 rfl
      (allInner first List.mem_cons_self) stack

end Rlp.X86_64
