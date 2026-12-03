import RlpProofs.ARM64.EncodeCopyLoop
import RlpProofs.ARM64.EncodePrefixBytes

namespace Rlp.ARM64
open Rlp.Layout Crypto.ARM64.Imported

/-- An actual completed copy reads exactly the portable input slice and
places its bytes in the output at the given payload offset. -/
theorem CopyRange.payload {before after : Arm64.Memory} {dataBase outputBase : Addr}
    {bytes : ByteArray} {dataOffset itemOffset outputOffset length : Nat}
    (input : BytesAt before.read8 dataBase dataOffset bytes)
    (inside : itemOffset + length ≤ bytes.size)
    (copy : CopyRange before after (dataBase + BitVec.ofNat 64 (dataOffset + itemOffset))
      (outputBase + BitVec.ofNat 64 outputOffset) length) :
    BytesAt after.read8 outputBase outputOffset (bytes.extract itemOffset (itemOffset + length)) := by
  intro index
  obtain ⟨i, fits⟩ := index
  have lane : i < length := by
    rw [ByteArray.size_extract, Nat.min_eq_left inside] at fits
    omega
  have actual := copy.copied i lane
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at actual
  change after.read8 (outputBase + BitVec.ofNat 64 (outputOffset + i)) = _
  rw [actual]
  exact encode_payload_slice_byte input inside lane

end Rlp.ARM64
