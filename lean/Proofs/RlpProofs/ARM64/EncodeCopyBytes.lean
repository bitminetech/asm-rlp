import RlpProofs.ARM64.EncodeCopyPair
import Proofs.ARM64.ImportedPaddingFinish

namespace Rlp.ARM64
open Crypto.ARM64.Imported

private theorem read64_byte (memory : Arm64.Memory) (source : Addr) (lane : Fin 8) :
    (memory.read64 source).extractLsb' (8 * lane.val) 8 =
      memory.read8 (source + BitVec.ofNat 64 lane.val) := by
  obtain ⟨k, bound⟩ := lane
  interval_cases k <;> simp only [Arm64.Memory.read64, Nat.reduceMul, BitVec.add_zero]
  · exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.reduceSub]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.reduceSub]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.reduceSub]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 32), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.reduceSub]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 40), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 32), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.reduceSub]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 48), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 40), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 32), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.reduceSub]
    exact BitVec.extractLsb'_append_eq_right
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 56), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 48), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 40), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 32), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16), Nat.reduceSub,
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8), Nat.reduceSub]
    exact BitVec.extractLsb'_eq_self

/-- At each emitted lane the physical load and store reproduce the original
input byte, including all eight little-endian lanes of a word transfer. -/
theorem EncodeCopyWidth.copy_byte (kind : EncodeCopyWidth) (memory : Arm64.Memory)
    (source destination : Addr) (lane : Nat) (fits : lane < kind.size.bytes) :
    (memory.writeSized kind.size destination (memory.readSized kind.size false source)).read8
        (destination + BitVec.ofNat 64 lane) =
      memory.read8 (source + BitVec.ofNat 64 lane) := by
  cases kind with
  | word =>
    have inside : lane < 8 := fits
    exact (write64_byte memory destination (memory.read64 source) ⟨lane, inside⟩).trans
      (read64_byte memory source ⟨lane, inside⟩)
  | byte =>
    have inside : lane < 1 := fits
    have zero : lane = 0 := by omega
    subst lane
    simp [EncodeCopyWidth.size, Arm64.Memory.readSized, Arm64.Memory.writeSized, read8_write8]

end Rlp.ARM64
