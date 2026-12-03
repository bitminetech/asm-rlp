import RlpProofs.ARM64.EncodeWriteTrace

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference EthLib.Base.ByteOrder
open Rlp.Baseline (Event)
open Crypto.Baseline (Region)

private theorem digitNoReads (site : EncodeLengthSite) (base sp out value : Addr) (width : Nat) :
    (site.digitEvents base sp out value width).flatMap (·.reads) = [] := by
  induction width generalizing out with
  | zero => rfl
  | succ width ih =>
    simp only [EncodeLengthSite.digitEvents, encodeByteEvent, measureEvent, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, ih]

private theorem prefixNoReads (site : EncodeLengthSite) (base sp out : Addr) (payload : Nat) :
    (site.longPrefixEvents base sp out payload).flatMap (·.reads) = [] := by
  simp only [EncodeLengthSite.longPrefixEvents, encodeByteEvent, measureEvent, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, digitNoReads]

theorem encode_list_record_reads (base sp slot out : Addr) (payload : Nat) :
    (encodeListRecordEvents base sp slot out payload).flatMap (·.reads) = measureByteRange slot 8 := by
  unfold encodeListRecordEvents encodeListEmitEvents
  by_cases small : payload < 56
  · rw [if_pos small]
    simp [encodeShortListEvents, encodeByteEvent, measureEvent, List.flatMap_append]
  · rw [if_neg small]
    simp only [encodeLongListEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      measureEvent, List.nil_append, List.append_nil, (encode_list_search_no_accesses base sp payload 1).1, prefixNoReads]

private theorem selectionReads (base sp source : Addr) (n : Nat) (byte : UInt8) :
    (encodeByteSelectionEvents base sp source n byte).flatMap (·.reads) =
      if n = 1 then [source] else [] := by
  unfold encodeByteSelectionEvents
  split <;> split <;> rfl

theorem encode_byte_record_reads (base sp row source out : Addr) (n : Nat) (byte : UInt8) :
    (encodeByteRecordEvents base sp row source out n byte).flatMap (·.reads) =
      (measureByteRange (row+16#64) 8 ++ (if n=1 then [source] else [])) ++
        if n = 1 ∧ byte < 0x80 then [] else measureByteRange source n := by
  unfold encodeByteRecordEvents encodeBytesAtSelectionEvents
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, measureEvent,
    List.nil_append, List.append_nil, selectionReads]
  by_cases low : n = 1 ∧ byte < 0x80
  · rw [if_pos low, encodeByteRoute, if_pos low]
    simp only [encodeByteEvent, measureEvent, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      List.append_nil]
  · rw [if_neg low, encodeByteRoute, if_neg low]
    by_cases short : n < 56
    · rw [if_pos short]
      simp only [encodeShortBytesEvents, encodeShortBytesHeaderEvents, encodeByteEvent, measureEvent,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append,
        (encode_copy_lanes base sp source (out+1#64) n).1, List.append_assoc]
    · rw [if_neg short]
      simp only [encodeLongBytesEvents, encodeByteWidthEvents, measureEvent, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, prefixNoReads, List.append_assoc,
        (encode_copy_lanes base sp source (out+BitVec.ofNat 64 (1+byteLength n)) n).1]

/-- Apart from a measured list slot, all accesses of a record read exactly
the table entry or the ABI-authorized immutable byte payload. -/
theorem encode_record_read_bound {records : Array Record} {bytes : ByteArray}
    (wf : WellFormed records bytes) {i : Nat} (inside : i < records.size)
    {base sp : Addr} {items data scratch out : Region} {itemsOffset dataOffset : Nat}
    (itemPacked : 24 ≤ itemsOffset) (itemExtent : itemsOffset+32*records.size ≤ items.bytes)
    (itemValid : items.Valid) (dataExtent : dataOffset+bytes.size ≤ data.bytes) (dataValid : data.Valid)
    (a : Addr)
    (member : a ∈
      (encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records bytes i).flatMap (·.reads)) :
    (Call.encode items data scratch out itemsOffset dataOffset records bytes).inputReadable a ∨
      a ∈ measureByteRange (scratch.base+BitVec.ofNat 64 (8+8*i)) 8 := by
  let table := items.base+BitVec.ofNat 64 itemsOffset
  let descriptor := items.base+BitVec.ofNat 64 (itemsOffset+32*i)
  let row := recordAt records i
  let dest := out.base+BitVec.ofNat 64 (24+(wireSpan (wirePiece records bytes) 0 i).size)
  have tableValid : (Region.mk table (32*records.size)).Valid :=
    (subregion itemValid itemExtent (by omega)).1
  have tableLane {off : Nat} (bound : off+8 ≤ 32) (h : a ∈ measureByteRange (descriptor+BitVec.ofNat 64 off) 8) :
      (Call.encode items data scratch out itemsOffset dataOffset records bytes).inputReadable a := by
    obtain ⟨lane, le, eq⟩ := List.mem_map.mp h
    have ptr : a = table+BitVec.ofNat 64 (32*i+off+lane) := by
      rw [← eq]
      simp only [descriptor, table, BitVec.ofNat_add, BitVec.add_assoc]
    rw [ptr]
    exact .inl (.inr (caller_region_contains_offset _ tableValid _ (by omega)))
  have selected : a ∈ measureByteRange descriptor 8 ++ measureByteRange (descriptor+8#64) 8 ∨
      a ∈ (encodeRecordBodyEvents base sp items data scratch itemsOffset dataOffset records bytes i dest).flatMap (·.reads) := by
    simpa only [encodeRecordEvents, encodeSelectEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      measureEvent, List.nil_append, List.append_nil, List.mem_append, or_assoc, descriptor, dest] using member
  rcases selected with part | body
  · rcases List.mem_append.mp part with low | high
    · exact .inl (tableLane (off := 0) (by decide) (by simpa using low))
    · exact .inl (tableLane (off := 8) (by decide) high)
  · cases kind : row.kind with
    | list =>
      have asList : (recordAt records i).kind = .list := kind
      rw [encodeRecordBodyEvents, asList, encode_list_record_reads] at body
      exact .inr body
    | bytes =>
      have asBytes : (recordAt records i).kind = .bytes := kind
      rw [encodeRecordBodyEvents, asBytes, encode_byte_record_reads] at body
      let source := data.base+BitVec.ofNat 64 (dataOffset+row.offset)
      have shape := (wf.record i inside).2.2
      rw [asBytes] at shape
      have span : row.offset+row.length ≤ bytes.size := shape.2
      have takes (k : Nat) (fits : k < row.length) :
          (Call.encode items data scratch out itemsOffset dataOffset records bytes).inputReadable
            (source+BitVec.ofNat 64 k) := by
        have dataRegion : (Region.mk (data.base+BitVec.ofNat 64 dataOffset) bytes.size).Valid :=
          (subregion dataValid dataExtent (by omega)).1
        have own := caller_region_contains_offset _ dataRegion (row.offset+k) (by omega)
        apply Or.inr
        apply Or.inr
        simpa only [Nat.one_mul, source, BitVec.ofNat_add, BitVec.add_assoc] using own
      apply Or.inl
      rcases List.mem_append.mp body with lead | copied
      · rcases List.mem_append.mp lead with length | sampled
        · exact tableLane (off := 16) (by decide) length
        · by_cases one : row.length = 1
          · rw [if_pos one] at sampled
            have exactAddr : a = source := List.mem_singleton.mp sampled
            rw [exactAddr]
            simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using takes 0 (by omega)
          · simp only [row, if_neg one, List.not_mem_nil] at sampled
      · by_cases literal : row.length = 1 ∧ bytes[row.offset]! < 0x80
        · simp only [row, if_pos literal, List.not_mem_nil] at copied
        · rw [if_neg literal] at copied
          obtain ⟨k, bound, rfl⟩ := List.mem_map.mp copied
          exact takes k (List.mem_range.mp bound)

end Rlp.ARM64
