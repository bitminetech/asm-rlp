import RlpProofs.ARM64.EncodePrefix
import RlpProofs.EncodeStream

namespace Rlp.ARM64
open EthLib.Serialization.Rlp EthLib.Base.ByteOrder

/-- Reading a finite native input slice produces the corresponding portable
bytearray lane from the ABI's immutable input payload. -/
theorem encode_payload_slice_byte {data : ByteArray} {m : Crypto.Baseline.Memory}
    {base : Addr} {payloadOffset itemOffset itemLen i : Nat}
    (input : Rlp.Layout.BytesAt m base payloadOffset data)
    (range : itemOffset + itemLen ≤ data.size) (index : i < itemLen) :
    m (base + BitVec.ofNat 64 (payloadOffset + itemOffset + i)) =
      ((data.extract itemOffset (itemOffset + itemLen))[i]'(by
        rw [ByteArray.size_extract, Nat.min_eq_left range]
        omega)).toBitVec := by
  have within : itemOffset + i < data.size := by omega
  have actual := input ⟨itemOffset + i, within⟩
  simp only [ByteArray.getElem_extract]
  simpa only [Nat.add_assoc] using actual

/-- With a measured short-list total the ARM64 bias 0xbf produces the
canonical prefix byte because the total includes the one-byte header. -/
theorem encode_short_list_prefix_spec {payload : Nat} (short : payload < 56) :
    lengthPrefix .list payload = .ok ⟨#[UInt8.ofNat (payload + 1 + 0xbf)]⟩ := by
  rw [lengthPrefix, if_pos short]
  change Except.ok (⟨#[UInt8.ofNat (192 + payload)]⟩ : ByteArray) = _
  rw [show 192 + payload = payload + 1 + 0xbf by omega]

theorem encode_short_bytes_prefix_spec {payload : Nat} (short : payload < 56) :
    lengthPrefix .bytes payload = .ok ⟨#[UInt8.ofNat (payload + 0x80)]⟩ := by
  simp [lengthPrefix, PayloadKind.offset, if_pos short, Nat.add_comm 128]

theorem encode_long_prefix_spec (kind : PayloadKind) {payload : Nat}
    (long : 56 ≤ payload) (fits : payload < 2^64) :
    lengthPrefix kind payload = .ok
      (⟨#[UInt8.ofNat (kind.offset + 55 + byteLength payload)]⟩ ++ bigEndian payload) := by
  simp [lengthPrefix, if_neg (Nat.not_lt_of_ge long), bigEndian, ByteArray.size, show payload < 18446744073709551616 from fits]

end Rlp.ARM64
