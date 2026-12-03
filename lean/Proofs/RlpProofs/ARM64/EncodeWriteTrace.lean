import RlpProofs.ARM64.EncodeCopyAccess
import RlpProofs.ARM64.EncodeSuccessBody

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference EthLib.Base.ByteOrder EthLib.Serialization.Rlp
open Rlp.Baseline (Event)
open Crypto.Baseline (Region)

private theorem singletonRange (out : Addr) : measureByteRange out 1 = [out] := by
  change [out + 0#64] = [out]
  simp only [BitVec.add_zero]

theorem encode_digits_writes (site : EncodeLengthSite) (base sp out value : Addr) (width : Nat) :
    (site.digitEvents base sp out value width).flatMap (·.writes) = measureByteRange out width := by
  induction width generalizing out with
  | zero => rfl
  | succ width ih =>
    simp only [EncodeLengthSite.digitEvents, encodeByteEvent, measureEvent, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, ih]
    simpa only [Nat.add_comm 1 width, singletonRange] using encode_range_append out 1 width

theorem encode_long_prefix_writes (site : EncodeLengthSite) (base sp out : Addr) (payload : Nat) :
    (site.longPrefixEvents base sp out payload).flatMap (·.writes) =
      measureByteRange out (1+byteLength payload) := by
  simp only [EncodeLengthSite.longPrefixEvents, encodeByteEvent, measureEvent, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, encode_digits_writes]
  simpa only [singletonRange] using encode_range_append out 1 (byteLength payload)

theorem encode_list_search_no_accesses (base sp : Addr) (payload width : Nat) :
    (encodeListInferEvents base sp payload width).flatMap (·.reads) = [] ∧
      (encodeListInferEvents base sp payload width).flatMap (·.writes) = [] := by
  rw [encodeListInferEvents]
  by_cases full : width = 8
  · rw [if_pos full]
    exact ⟨rfl,rfl⟩
  · rw [if_neg full]
    by_cases more : width < byteLength payload
    · rw [if_pos more]
      obtain ⟨reads,writes⟩ := encode_list_search_no_accesses base sp payload (width+1)
      simp only [List.flatMap_append, encodeListCandidateEvents, encodeListFitEvents, measureEvent,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, reads, writes, and_self]
    · rw [if_neg more]
      exact ⟨rfl,rfl⟩
termination_by byteLength payload - width
decreasing_by omega

theorem encode_list_record_writes (base sp slot out : Addr) (payload : Nat) :
    (encodeListRecordEvents base sp slot out payload).flatMap (·.writes) =
      measureByteRange out (prefixSize payload) := by
  unfold encodeListRecordEvents encodeListEmitEvents
  by_cases small : payload < 56
  · rw [if_pos small, prefixSize, if_pos small]
    simp only [encodeShortListEvents, measureEvent, encodeByteEvent, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, singletonRange]
  · rw [if_neg small, prefix_long (by omega)]
    simp only [encodeLongListEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      measureEvent, List.nil_append, (encode_list_search_no_accesses base sp payload 1).2, encode_long_prefix_writes]

private theorem selection_no_writes (base sp source : Addr) (n : Nat) (byte : UInt8) :
    (encodeByteSelectionEvents base sp source n byte).flatMap (·.writes) = [] := by
  unfold encodeByteSelectionEvents
  split <;> split <;> rfl

/-- The count of stores in every byte-string branch is its exact canonical
length, including the one-byte literal and zero-byte payload cases. -/
theorem encode_byte_record_writes (base sp row source out : Addr)
    (n : Nat) (byte : UInt8) :
    (encodeByteRecordEvents base sp row source out n byte).flatMap (·.writes) =
      measureByteRange out (if n = 1 ∧ byte < 0x80 then 1 else prefixSize n+n) := by
  unfold encodeByteRecordEvents encodeBytesAtSelectionEvents
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, measureEvent,
    List.nil_append, selection_no_writes]
  by_cases low : n = 1 ∧ byte < 0x80
  · rw [if_pos low, encodeByteRoute, if_pos low]
    simp only [encodeByteEvent, measureEvent, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      List.append_nil, singletonRange]
  · rw [if_neg low, encodeByteRoute, if_neg low]
    by_cases short : n < 56
    · rw [if_pos short, prefixSize, if_pos short]
      simp only [encodeShortBytesEvents, encodeShortBytesHeaderEvents, encodeByteEvent, measureEvent,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
        (encode_copy_lanes base sp source (out+1#64) n).2]
      simpa only [singletonRange] using encode_range_append out 1 n
    · rw [if_neg short, prefix_long (by omega)]
      simp only [encodeLongBytesEvents, encodeByteWidthEvents, measureEvent, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, encode_long_prefix_writes,
        (encode_copy_lanes base sp source (out+BitVec.ofNat 64 (1+byteLength n)) n).2]
      exact encode_range_append out (1+byteLength n) n

private theorem wire_piece_size_bytes {records : Array Record} {bytes : ByteArray}
    (wf : WellFormed records bytes) {i : Nat} (inside : i < records.size)
    (fits : subtreeLength records bytes i < wordLimit) (kind : (recordAt records i).kind = .bytes) :
    (wirePiece records bytes i).size = leafLength bytes (recordAt records i).offset (recordAt records i).length := by
  have fields := (wf.record i inside).2.2
  rw [kind] at fields
  have one : (recordAt records i).items = 1 := fields.1
  have w := (encode_subtree_span wf i inside fits).2
  simp only [one, wireSpan, ByteArray.append_empty] at w
  rw [w, subtreeLength_eq records bytes i inside]
  simp only [recordLength, kind]

private theorem wire_piece_size_list {records : Array Record} {bytes : ByteArray}
    {i : Nat} (inside : i < records.size)
    (fits : subtreeLength records bytes i < wordLimit) (kind : (recordAt records i).kind = .list) :
    (wirePiece records bytes i).size =
      prefixSize ((childrenOf records i).map (subtreeLength records bytes)).sum := by
  let payload := ((childrenOf records i).map (subtreeLength records bytes)).sum
  have size := subtreeLength_eq records bytes i inside
  simp only [recordLength, kind] at size
  change subtreeLength records bytes i = prefixSize payload+payload at size
  have fitsPayload : payload < wordLimit := by omega
  obtain ⟨p, encoded, length⟩ := prefix_exact .list payload fitsPayload
  simp only [wirePiece, kind]
  change ((lengthPrefix .list payload).toOption.getD ByteArray.empty).size = _
  rw [encoded]
  exact length

/-- A single record writes exactly the next contiguous portion of the
portable pointer-relative output. -/
theorem encode_record_store_lanes {records : Array Record} {bytes : ByteArray}
    (wf : WellFormed records bytes) {i : Nat} (inside : i < records.size)
    (rootFits : subtreeLength records bytes 0 < wordLimit)
    (base sp : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat) :
    (encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records bytes i).flatMap (·.writes) =
      measureByteRange (out.base+BitVec.ofNat 64 (24+(wireSpan (wirePiece records bytes) 0 i).size))
        (wirePiece records bytes i).size := by
  have fits := Nat.lt_of_le_of_lt (subtree_le_root wf i inside) rootFits
  simp only [encodeRecordEvents, encodeSelectEvents, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, measureEvent, List.nil_append, List.append_nil, encodeRecordBodyEvents]
  cases kind : (recordAt records i).kind with
  | bytes =>
    rw [encode_byte_record_writes, wire_piece_size_bytes wf inside fits kind]
    by_cases unit : (recordAt records i).length = 1
    · by_cases low : bytes[(recordAt records i).offset]! < 0x80 <;> simp [leafLength, unit, low]
    · simp [leafLength, unit]
  | list =>
    rw [encode_list_record_writes, wire_piece_size_list inside fits kind]

/-- The preorder loop starts each store range exactly where the previous
range ends. The physical output stores never reach unused capacity. -/
theorem encode_record_span_writes {records : Array Record} {bytes : ByteArray}
    (wf : WellFormed records bytes) (rootFits : subtreeLength records bytes 0 < wordLimit)
    (base sp : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat)
    (first count : Nat) (fits : first+count ≤ records.size) :
    ((List.range' first count).flatMap
      (encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records bytes)).flatMap (·.writes) =
      measureByteRange (out.base+BitVec.ofNat 64 (24+(wireSpan (wirePiece records bytes) 0 first).size))
        (wireSpan (wirePiece records bytes) first count).size := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.flatMap_cons, List.flatMap_append,
      encode_record_store_lanes wf (by omega) rootFits, ih (first+1) (by omega)]
    rw [wireSpan_next (wirePiece records bytes) 0 first, ByteArray.size_append, Nat.zero_add,
      wireSpan, ByteArray.size_append, ← encode_range_append]
    simp only [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_assoc]

theorem encode_success_store_lanes {records : Array Record} {bytes : ByteArray}
    (wf : WellFormed records bytes) (rootFits : subtreeLength records bytes 0 < wordLimit)
    (base sp : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat) :
    (encodeSuccessEvents base sp items data scratch out itemsOffset dataOffset records bytes).flatMap (·.writes) =
      measureByteRange (out.base+8#64) (16+(wireSpan (wirePiece records bytes) 0 records.size).size) := by
  have span := encode_record_span_writes wf rootFits base sp items data scratch out itemsOffset dataOffset
    0 records.size (by simp)
  simp only [encodeSuccessEvents, encodeAdmissionEvents, encodeRootEvents, encodeCapacityEvents, encodeHeaderEvents,
    encodeSetupEvents, encodeForwardEvents, EncodeExitGate.events, EncodeExitGate.offset, pairStoreEvent,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, measureEvent, List.nil_append, List.append_nil, span]
  change (measureByteRange (out.base+8#64) 8 ++ measureByteRange (out.base+8#64+8#64) 8) ++ _ = _
  rw [show measureByteRange (out.base+8#64) 8 ++ measureByteRange (out.base+8#64+8#64) 8 =
    measureByteRange (out.base+8#64) 16 from encode_range_append (out.base+8#64) 8 8]
  simpa only [wireSpan, ByteArray.size_empty, Nat.add_zero, BitVec.add_assoc] using
    encode_range_append (out.base+8#64) 16 (wireSpan (wirePiece records bytes) 0 records.size).size

end Rlp.ARM64
