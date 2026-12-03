import RlpProofs.ARM64.EncodeCopyEvents
import RlpProofs.ARM64.MeasureAccess

namespace Rlp.ARM64

/-- Adjacent little-endian ISA access lanes form one contiguous range. -/
theorem encode_range_append (base : Addr) (first rest : Nat) :
    measureByteRange base first ++ measureByteRange (base+BitVec.ofNat 64 first) rest =
      measureByteRange base (first+rest) := by
  simp only [measureByteRange, List.range_add, List.map_append, List.map_map, Function.comp_def,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem encode_range_sublist {base : Addr} {large start count : Nat} (fits : start+count ≤ large) :
    ∀ a ∈ measureByteRange (base+BitVec.ofNat 64 start) count, a ∈ measureByteRange base large := by
  intro a member
  obtain ⟨lane, bound, rfl⟩ := measure_range_member member
  exact List.mem_map.mpr ⟨start+lane, List.mem_range.mpr (by omega), rfl⟩

private theorem copy_tail_lanes (base sp source out : Addr) (n : Nat) :
    (encodeCopyTailEvents base sp source out n).flatMap (·.reads) = measureByteRange source n ∧
      (encodeCopyTailEvents base sp source out n).flatMap (·.writes) = measureByteRange out n := by
  induction n generalizing source out with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨reads,writes⟩ := ih (source+1#64) (out+1#64)
    simp only [encodeCopyTailEvents, EncodeCopyWidth.events, encodeStoreEvent, measureEvent,
      List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.nil_append, List.append_nil, reads, writes,
      EncodeCopyWidth.size, Arm64.MemWidth.bytes]
    exact ⟨(encode_range_append source 1 n).trans (by rw [Nat.add_comm]),
      (encode_range_append out 1 n).trans (by rw [Nat.add_comm])⟩

/-- Every payload read and output write in the native word and tail loops
belongs to the exact borrowed or reserved extent. -/
theorem encode_copy_lanes (base sp source out : Addr) (n : Nat) :
    (encodeCopyEvents base sp source out n).flatMap (·.reads) = measureByteRange source n ∧
      (encodeCopyEvents base sp source out n).flatMap (·.writes) = measureByteRange out n := by
  rw [encodeCopyEvents]
  by_cases small : n < 8
  · rw [if_pos small]
    exact copy_tail_lanes base sp source out n
  · rw [if_neg small]
    obtain ⟨reads,writes⟩ := encode_copy_lanes base sp (source+8#64) (out+8#64) (n-8)
    simp only [EncodeCopyWidth.events, encodeStoreEvent, measureEvent,
      List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.nil_append, List.append_nil, reads, writes,
      EncodeCopyWidth.size, Arm64.MemWidth.bytes]
    exact ⟨(encode_range_append source 8 (n-8)).trans (by rw [show 8+(n-8) = n by omega]),
      (encode_range_append out 8 (n-8)).trans (by rw [show 8+(n-8) = n by omega])⟩
termination_by n
decreasing_by omega

end Rlp.ARM64
