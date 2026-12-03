import RlpProofs.ARM64.EncodeSerial
import RlpProofs.ARM64.EncodeReadTrace
import RlpProofs.ARM64.EncodeFrameSafe

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event Placement)
open Crypto.Baseline (Region Authority)

def encodeWrittenOutput (records : Array Record) (bytes : ByteArray) (scratch output : Region) (a : Addr) : Prop :=
  ∃ wire, rlp_encode records bytes scratch.bytes output.bytes = .ok wire ∧
    (Region.mk (output.base+8#64) (16+wire.size)).Contains a

/-- The only output writes are the two ABI header words and the emitted
canonical wire bytes. Refusal paths publish no output words. -/
theorem encode_body_writes {records : Array Record} {bytes : ByteArray}
    {items data scratch output : Region} {itemsOffset dataOffset : Nat} {base sp : Addr}
    (wf : WellFormed records bytes) (valid : output.Valid) :
    WritesTo (encodeBodyEvents base sp items data scratch output itemsOffset dataOffset records bytes)
      (fun a => output.Contains a ∧ encodeWrittenOutput records bytes scratch output a) := by
  by_cases admitted : EncodeAdmittedBySize records bytes scratch.bytes output.bytes
  · rw [encodeBodyEvents, if_pos admitted]
    obtain ⟨enough, fits, room⟩ := admitted
    obtain ⟨encoded, size⟩ := encode_stream wf scratch.bytes output.bytes enough fits room
    refine WritesTo.of_flatMap (encode_success_store_lanes wf (by omega) base sp items data scratch output itemsOffset dataOffset) ?_
    intro a member
    let wire := wireSpan (wirePiece records bytes) 0 records.size
    have slice := subregion (start := 8) (len := 16+wire.size) valid (by dsimp [wire]; omega) (by omega)
    have address : a ∈ measureByteRange (output.base+8#64) (16+wire.size) := member
    obtain ⟨i, validI, rfl⟩ := List.mem_map.mp address
    have included := caller_region_contains_offset _ slice.1 i (List.mem_range.mp validI)
    exact ⟨slice.2 _ included, wire, encoded, included⟩
  · rw [encodeBodyEvents, if_neg admitted]
    exact WritesTo.of_flatMap (encode_refusal_no_stores base sp items data scratch output records bytes) (by simp)

private theorem encode_body_reads {records : Array Record} {bytes : ByteArray}
    {items data scratch output : Region} {itemsOffset dataOffset : Nat} {base sp : Addr}
    {m : Crypto.Baseline.Memory} {previous : List Addr}
    (valid : (Call.encode items data scratch output itemsOffset dataOffset records bytes).valid m)
    (initialized : ¬(scratch.bytes < scratchSize records.size ∨ wordLimit ≤ subtreeLength records bytes 0) →
      ∀ i < records.size, ∀ a ∈ measureByteRange (scratch.base+BitVec.ofNat 64 (8+8*i)) 8, a ∈ previous) :
    ReadsFrom (encodeBodyEvents base sp items data scratch output itemsOffset dataOffset records bytes)
      (fun a => ((Call.encode items data scratch output itemsOffset dataOffset records bytes).inputReadable a ∨
        (Call.encode items data scratch output itemsOffset dataOffset records bytes).headerReadable a) ∨ a ∈ previous) := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  have assoc (a : Addr) (h : call.inputReadable a ∨ call.headerReadable a ∨ a ∈ previous) :
      (call.inputReadable a ∨ call.headerReadable a) ∨ a ∈ previous := by
    rcases h with input | header | written
    · exact .inl (.inl input)
    · exact .inl (.inr header)
    · exact .inr written
  by_cases admitted : EncodeAdmittedBySize records bytes scratch.bytes output.bytes
  · rw [encodeBodyEvents, if_pos admitted]
    have fits : ¬(scratch.bytes < scratchSize records.size ∨ wordLimit ≤ subtreeLength records bytes 0) := by
      rintro (small | large)
      · have cap := admitted.1
        omega
      · have room := admitted.2.1
        omega
    exact (encode_success_read_bound valid previous (initialized fits)).mono assoc
  · rw [encodeBodyEvents, if_neg admitted]
    exact (encode_refusal_read_bound valid.2 previous (fun reached a h =>
      initialized reached 0 valid.1.2.2.1.nonempty a (by simpa using h))).mono assoc

/-- Combining the verified measurement writes with the encoder's exact
address trace establishes initialization before any scratch or stack read. -/
theorem encode_access_trace
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {state final : Arm64.State} {middle : List Event}
    (entry : Rlp.Baseline.Entry target .encode
      (.encode items data scratch output itemsOffset dataOffset records bytes) p auth state)
    (measureEvents : middle = measureCallEvents p.code.base p.stack.base items data scratch
      itemsOffset dataOffset records bytes)
    (measureAccess : AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
      scratch.Contains [] middle)
    (measureWrites : MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle) :
    let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
    AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a) (wrapperWritable call p.stack) []
      (encodeEvents p.code.base state.sp p.stack.base items data scratch output itemsOffset dataOffset records bytes) := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  let frame := p.stack.base
  let begin := encodeEntryEvents p.code.base state.sp frame
  let body := encodeBodyEvents p.code.base frame items data scratch output itemsOffset dataOffset records bytes
  let finish := encodeExitEvents p.code.base frame
  let Read := fun a => call.inputReadable a ∨ call.headerReadable a
  have wf : WellFormed records bytes := entry.2.1.1.2.2.1
  have first := encode_entry_access call p.code.base state.sp p.stack
    entry.2.2.1.2.1 entry.2.2.2.1
  have reverse : AccessTrace Read (wrapperWritable call p.stack) [] middle :=
    measureAccess.mono (fun a h => h.elim Or.inl (fun hdr => .inr (.inl hdr)))
      (fun a h => .inr ⟨scratch, by simp [call,Call.mutableRegions], h⟩)
  have beforeBody : AccessTrace Read (wrapperWritable call p.stack) [] (begin ++ middle) :=
    first.append (reverse.prior_mono (by simp))
  let prior := ((begin ++ middle).flatMap (·.writes)) ++ []
  have initialized (reached : ¬(scratch.bytes < scratchSize records.size ∨ wordLimit ≤ subtreeLength records bytes 0))
      (i : Nat) (inside : i < records.size)
      (a : Addr) (slot : a ∈ measureByteRange (scratch.base+BitVec.ofNat 64 (8+8*i)) 8) : a ∈ prior := by
    have fits (j : Nat) (hi : j < records.size) : subtreeLength records bytes j < wordLimit :=
      Nat.lt_of_le_of_lt (subtree_le_root wf j hi) (Nat.lt_of_not_ge (fun over => reached (.inr over)))
    have cutoff : measureCallCutoff records bytes scratch.bytes = 0 := by
      rw [measureCallCutoff, if_neg (fun short => reached (.inl short)), cutoff_zero fits]
    obtain ⟨lane, bound, loc⟩ := measure_range_member slot
    apply List.mem_append.mpr (.inl ?_)
    rw [List.flatMap_append]
    apply List.mem_append.mpr (.inr ((measureWrites.exactSlots a).2 ?_))
    rw [cutoff]
    exact ⟨i, Nat.zero_le _, inside, lane, bound, loc⟩
  have writes := encode_body_writes (base:=p.code.base) (sp:=frame)
    (items:=items) (data:=data) (scratch:=scratch) (itemsOffset:=itemsOffset) (dataOffset:=dataOffset) wf entry.2.1.2.1
  have forward : AccessTrace Read (wrapperWritable call p.stack) prior body :=
    .of_bounds (encode_body_reads entry.2.1 initialized)
      (fun event member addr store => .inr ⟨output, by simp [call,Call.mutableRegions], (writes event member addr store).1⟩)
  have full := beforeBody.append forward
  have exit := encode_exit_access call p.code.base state.sp p.stack
    ((((begin ++ middle) ++ body).flatMap (·.writes)) ++ []) (by
      intro a member
      simp only [List.flatMap_append, List.mem_append, or_assoc]
      exact .inl member)
  simpa only [encodeEvents, ← measureEvents] using full.append exit

end Rlp.ARM64
