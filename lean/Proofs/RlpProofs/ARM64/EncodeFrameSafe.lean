import RlpProofs.ARM64.EncodeFrameEvents
import RlpProofs.ARM64.ProtectedAccessTrace

namespace Rlp.ARM64
open Rlp.Layout Crypto.ARM64.Imported
open Rlp.Baseline (Event StackAccess)
open Crypto.Baseline (Region)

/-- The three paired prologue saves initialize precisely the six epilogue words. -/
theorem encode_entry_writes (base sp frame : Addr) :
    (encodeEntryEvents base sp frame).flatMap (·.writes) =
      measureByteRange frame 8 ++ measureByteRange (frame+8#64) 8 ++
      measureByteRange (frame+16#64) 8 ++ measureByteRange (frame+24#64) 8 ++
      measureByteRange (frame+32#64) 8 ++ measureByteRange (frame+40#64) 8 := by
  simp only [encodeEntryEvents, encodeSizeSavePair, measureEvent, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc, BitVec.add_assoc]
  rfl

theorem encode_exit_reads (base frame : Addr) :
    (encodeExitEvents base frame).flatMap (·.reads) =
      measureByteRange (frame+32#64) 8 ++ measureByteRange (frame+40#64) 8 ++
      measureByteRange (frame+16#64) 8 ++ measureByteRange (frame+24#64) 8 ++
      measureByteRange frame 8 ++ measureByteRange (frame+8#64) 8 := by
  simp only [encodeExitEvents, encodeSizeRestorePair, measureEvent, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc, BitVec.add_assoc]
  rfl

theorem encode_entry_writes_stack (base sp : Addr) (stack : Region)
    (valid : stack.Valid) (size : stack.bytes = 48) :
    WritesTo (encodeEntryEvents base sp stack.base) stack.Contains := by
  refine WritesTo.of_flatMap (encode_entry_writes base sp stack.base) ?_
  intro a member
  have region {i : Nat} (room : i+8 ≤ 48)
      (inside : a ∈ measureByteRange (stack.base + BitVec.ofNat 64 i) 8) : stack.Contains a := by
    obtain ⟨lane, fits, address⟩ := measure_range_member inside
    rw [address]
    exact caller_region_contains_offset _ valid _ (by omega)
  simp only [List.mem_append, or_assoc] at member
  rcases member with h | h | h | h | h | h
  · exact region (i:=0) (by decide) (by simpa using h)
  · exact region (i:=8) (by decide) h
  · exact region (i:=16) (by decide) h
  · exact region (i:=24) (by decide) h
  · exact region (i:=32) (by decide) h
  · exact region (i:=40) (by decide) h

theorem encode_entry_access (call : Call) (base sp : Addr) (stack : Region)
    (valid : stack.Valid) (size : stack.bytes = 48) :
    AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call stack) [] (encodeEntryEvents base sp stack.base) := by
  apply AccessTrace.of_bounds
  · exact ReadsFrom.of_flatMap (by rfl : (encodeEntryEvents base sp stack.base).flatMap (·.reads) = [])
      (by simp)
  · intro e hm a wrote
    exact .inl (encode_entry_writes_stack base sp stack valid size e hm a wrote)

theorem encode_exit_access (call : Call) (base sp : Addr) (stack : Region) (prior : List Addr)
    (kept : ∀ a ∈ (encodeEntryEvents base sp stack.base).flatMap (·.writes), a ∈ prior) :
    AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call stack) prior (encodeExitEvents base stack.base) := by
  apply AccessTrace.of_bounds
  · refine ReadsFrom.of_flatMap (encode_exit_reads base stack.base) ?_
    intro a h
    apply Or.inr (kept a ?_)
    rw [encode_entry_writes]
    simp only [List.mem_append] at h ⊢
    tauto
  · exact WritesTo.of_flatMap
      (by rfl : (encodeExitEvents base stack.base).flatMap (·.writes) = []) (by simp)

private theorem atFrame {stack : Region} {event : Event} {rest : List Event}
    (bottom : event.sp = stack.base) : StackAccess stack event rest := by
  simp [StackAccess, bottom]

private theorem middleStack {stack : Region} {middle rest : List Event}
    (frame : ∀ event ∈ middle, event.sp = stack.base) (tail : StackTrace stack rest) :
    StackTrace stack (middle ++ rest) := by
  induction middle with
  | nil => exact tail
  | cons e later ih =>
    exact ⟨atFrame (frame e List.mem_cons_self),
      ih (fun event h => frame event (List.mem_cons_of_mem e h))⟩

theorem encode_frame_stack {stack : Region} {middle : List Event} {base sp : Addr}
    (size : stack.bytes = 48) (top : sp = stack.base + 48#64)
    (frame : ∀ e ∈ middle, e.sp = stack.base) :
    StackTrace stack ((encodeEntryEvents base sp stack.base ++ middle) ++ encodeExitEvents base stack.base) := by
  have topOffset : (stack.base+48#64-stack.base).toNat = 48 := by
    rw [BitVec.add_comm stack.base, BitVec.add_sub_cancel]
    rfl
  have exitStack : StackTrace stack (encodeExitEvents base stack.base) := by
    change StackAccess stack _ _ ∧ StackAccess stack _ _ ∧ StackAccess stack _ _ ∧ StackAccess stack _ [] ∧ True
    exact ⟨atFrame rfl, atFrame rfl, atFrame rfl,
      by simp [StackAccess, measureEvent, topOffset, size], trivial⟩
  rw [List.append_assoc]
  simp only [encodeEntryEvents, List.cons_append, List.nil_append, StackTrace]
  refine ⟨?_, atFrame rfl, atFrame rfl, atFrame rfl, atFrame rfl, atFrame rfl, atFrame rfl,
    atFrame rfl, atFrame rfl, middleStack frame exitStack⟩
  have bottom : (stack.base-stack.base).toNat = 0 := by simp
  simp only [StackAccess, encodeSizeSavePair, measureEvent, top, topOffset, size, List.head?_cons,
    Option.map_some, Option.getD_some, bottom, Nat.min_zero, Nat.le_refl, Nat.zero_le, implies_true, and_self]

end Rlp.ARM64
