import RlpProofs.EncodeStream
import RlpProofs.RISCV64.EncodeSelectScope

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region Memory)
open Rlp.Layout Rlp.Reference
open EthLib.Serialization.Rlp

theorem encode_shift_word {m : Memory} {base : Addr} {off delta value : Nat}
    (word : WordAt m base (off+delta) value) :
    WordAt m (base + BitVec.ofNat 64 off) delta value := by
  refine ⟨word.1,fun lane => ?_⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.add_assoc]
  exact word.2 lane

theorem encode_record_fields {m : Memory} {items : Region} {io : Nat}
    {rs : Array Record} (table : ItemsAt m items io rs) {i : Nat} (inside : i < rs.size) :
    RecordAt m items.base (io + 32 * i) (recordAt rs i) := by
  simpa only [recordAt, Array.getElem?_eq_getElem inside, Option.getD_some] using table.2 ⟨i,inside⟩

theorem encode_slice_size {data : ByteArray} {offset count : Nat} (inside : offset + count ≤ data.size) :
    (data.extract offset (offset+count)).size = count := by
  rw [ByteArray.size_extract, Nat.min_eq_left inside, Nat.add_sub_cancel_left]

theorem encode_slice_memory {m : Memory} {data : ByteArray} {base : Addr} {off start length : Nat}
    (images : BytesAt m base off data) :
    BytesAt m (base + BitVec.ofNat 64 off + BitVec.ofNat 64 start) 0
      (data.extract start (start+length)) := by
  rintro ⟨index,inside⟩
  have source := images ⟨start + index,ByteArray.getElem_extract_aux inside⟩
  simp only [Nat.zero_add,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [ByteArray.getElem_extract]
  simpa only [Nat.add_assoc] using source

theorem encode_wire_leaf {rs : Array Record} {data : ByteArray} {i : Nat}
    (kind : (recordAt rs i).kind = .bytes) :
    wirePiece rs data i = (encodeBytes (data.extract (recordAt rs i).offset
      ((recordAt rs i).offset+(recordAt rs i).length))).toOption.getD ByteArray.empty := by
  simp only [wirePiece,kind]

theorem encode_wire_list {rs : Array Record} {data : ByteArray} {i : Nat} (inside : i < rs.size)
    (kind : (recordAt rs i).kind = .list) :
    let payload := ((childrenOf rs i).map (subtreeLength rs data)).sum
    subtreeLength rs data i = prefixSize payload+payload ∧
      wirePiece rs data i = (lengthPrefix .list payload).toOption.getD ByteArray.empty := by
  have len := subtreeLength_eq rs data i inside
  simp only [recordLength,kind] at len
  exact ⟨len,by simp only [wirePiece,kind]⟩

#print axioms encode_record_fields
#print axioms encode_slice_memory
#print axioms encode_wire_list

end Rlp.RISCV64
