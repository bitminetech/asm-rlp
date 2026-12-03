import RlpProofs.X86_64.EncodePayloadPiece
import RlpProofs.EncodeStream

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference EthLib.Serialization.Rlp

theorem leaf_slice_size {data : ByteArray} {offset length : Nat} (bound : offset + length ≤ data.size) :
    (data.extract offset (offset+length)).size = length := by
  rw [ByteArray.size_extract, Nat.min_eq_left bound, Nat.add_sub_cancel_left]

theorem leaf_slice_at {data : ByteArray} {initial : Mem} {base : Val} {offset length : Nat}
    (bound : offset + length ≤ data.size) (source : BytesAt initial.read base 0 data) :
    BytesAt initial.read (base + BitVec.ofNat 64 offset) 0 (data.extract offset (offset+length)) := by
  intro ⟨i, hi⟩
  have fits : offset + i < data.size := by
    rw [leaf_slice_size bound] at hi
    omega
  have byte := source ⟨offset+i, fits⟩
  change initial.read (base + BitVec.ofNat 64 (0 + (offset+i))) = _ at byte
  change initial.read (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 (0 + i)) = _
  rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, ByteArray.getElem_extract]
  simpa only [Nat.zero_add] using byte

theorem BytesAt.preserve {base start : Val} {payload prelude : ByteArray} {before after : Mem}
    (bytes : BytesAt before.read base 0 payload) (piece : PieceMemory start before after prelude)
    (disjoint : ∀ i < payload.size, ∀ j < prelude.size,
      base + BitVec.ofNat 64 i ≠ start + BitVec.ofNat 64 j) :
    BytesAt after.read base 0 payload := by
  intro i
  rw [Nat.zero_add]
  have same := piece.frame (base + BitVec.ofNat 64 i.val) (by
    rintro ⟨j, hj, eq⟩
    exact disjoint i.val i.isLt j hj eq)
  rw [same]
  simpa only [Nat.zero_add] using bytes i

theorem leaf_wire_regular {records : Array Record} {data : ByteArray} {index : Nat}
    (kind : (recordAt records index).kind = .bytes)
    (fits : (recordAt records index).offset + (recordAt records index).length ≤ data.size) :
    let r := recordAt records index
    let payload := data.extract r.offset (r.offset+r.length)
    let prelude := (lengthPrefix .bytes payload.size).toOption.getD ByteArray.empty
    payload.size < wordLimit → isSingleLowByte payload = false →
      wirePiece records data index = prelude ++ payload := by
  dsimp only
  generalize eq : data.extract (recordAt records index).offset
      ((recordAt records index).offset + (recordAt records index).length) = payload
  intro fits ordinary
  simp only [wirePiece, kind, eq, encodeBytes, if_neg (by rw [ordinary]; decide : ¬ isSingleLowByte payload = true)]
  unfold lengthPrefix
  split <;> simp_all [Except.toOption, Except.bind, Bind.bind, Pure.pure, Except.pure, Option.getD, wordLimit]

theorem single_byte_array {data : ByteArray} (size : data.size = 1) {value : UInt8}
    (byte : data[0]'(by omega) = value) : data = ⟨#[value]⟩ := by
  apply ByteArray.ext
  apply Array.ext
  · exact size
  · intro i hi _
    have small : i < 1 := by exact size ▸ hi
    have zero : i = 0 := by omega
    subst i
    exact byte

theorem leaf_single_at {data : ByteArray} {m : Mem} {base : Val} (size : data.size = 1)
    (source : BytesAt m.read base 0 data) :
    data = ⟨#[UInt8.ofBitVec (m.read base)]⟩ := by
  apply single_byte_array size
  have observed := source ⟨0, by omega⟩
  change m.read (base + 0#64) = _ at observed
  rw [BitVec.add_zero] at observed
  apply UInt8.eq_of_toBitVec_eq
  exact observed.symm

theorem isSingleLowByte_native {data : ByteArray} {m : Mem} {base : Val} (size : data.size = 1)
    (source : BytesAt m.read base 0 data) :
    isSingleLowByte data = decide ((m.read base).toNat < 128) := by
  rw [leaf_single_at size source]
  rfl

end Rlp.X86_64
