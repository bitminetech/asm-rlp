import RlpProofs.EncodeStream
import RlpProofs.RISCV64.EncodeShortBody

namespace Rlp.RISCV64

open Rlp.Reference
open EthLib.Base.ByteOrder
open EthLib.Serialization.Rlp

theorem encode_short_wire_bytes (data : ByteArray) (small : data.size < 56)
    (prefixNeeded : isSingleLowByte data = false) :
    encodeBytes data = .ok (encodeShortBodyBytes data) := by
  simp [encodeBytes, prefixNeeded, lengthPrefix, small, PayloadKind.offset,
    encodeShortBodyBytes, bind, pure, Except.bind, Except.pure]

theorem encode_raw_wire_byte (data : ByteArray) (raw : isSingleLowByte data = true) :
    encodeBytes data = .ok data := by simp [encodeBytes, raw]

theorem encode_long_wire_prefix (kind : PayloadKind) {payload : Nat}
    (long : 56 ≤ payload) (fits : payload < wordLimit) :
    lengthPrefix kind payload =
      .ok (⟨#[UInt8.ofBitVec
        ((BitVec.ofNat 64 (kind.offset + 55) + BitVec.ofNat 64 (byteLength payload)).setWidth 8)]⟩ ++
        ⟨(toBE (byteLength payload) payload).toArray⟩) := by
  have width : byteLength payload ≤ 8 := byteLength_le_of_lt (show payload < 256^8 from fits)
  simp only [lengthPrefix, if_neg (Nat.not_lt.mpr long), if_pos (show payload < 2^64 from fits)]
  congr 5
  cases kind <;>
    apply UInt8.toNat_inj.mp <;>
    simp [PayloadKind.offset, bigEndian, ByteArray.size, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show byteLength payload < 2^64 by omega)] <;>
    omega

theorem encode_short_list_wire_prefix {payload : Nat} (small : payload < 56) :
    lengthPrefix .list payload = .ok ⟨#[UInt8.ofBitVec
      ((BitVec.ofNat 64 (prefixSize payload + payload) + 191#64).setWidth 8)]⟩ := by
  simp only [lengthPrefix, if_pos small, PayloadKind.offset, prefixSize]
  congr 4
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have h : 1 + payload < 2^64 := by omega
  rw [Nat.mod_eq_of_lt h]
  omega

#print axioms encode_short_wire_bytes
#print axioms encode_raw_wire_byte
#print axioms encode_long_wire_prefix
#print axioms encode_short_list_wire_prefix

end Rlp.RISCV64
