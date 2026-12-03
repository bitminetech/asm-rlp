import RlpProofs.ARM64.EncodeCopyState

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- Bytes outside the destination slice are untouched. Each destination
lane is the original source lane at that offset. -/
structure CopyRange (before after : Arm64.Memory) (source destination : Addr) (count : Nat) : Prop where
  copied : ∀ lane, lane < count →
    after.read8 (destination + BitVec.ofNat 64 lane) = before.read8 (source + BitVec.ofNat 64 lane)
  untouched : ∀ a, (∀ lane, lane < count → a ≠ destination + BitVec.ofNat 64 lane) →
    after.read8 a = before.read8 a

theorem CopyRange.empty (memory : Arm64.Memory) (source destination : Addr) :
    CopyRange memory memory source destination 0 := ⟨by simp, fun _ _ => rfl⟩

theorem EncodeCopyWidth.copied_range (kind : EncodeCopyWidth)
    (memory : Arm64.Memory) (source destination : Addr) :
    CopyRange memory
      (memory.writeSized kind.size destination (memory.readSized kind.size false source))
      source destination kind.size.bytes := by
  exact ⟨fun i inside => kind.copy_byte memory source destination i inside,
    fun a outside => kind.copy_outside memory source destination a outside⟩

private theorem copy_lane_injective (base : Addr) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (same : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have equality := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using equality

/-- Adjacent transfers jointly copy the whole slice when source and output
slices are disjoint. This remains valid for any supported word/byte split. -/
theorem CopyRange.append {start mid final : Arm64.Memory} {source destination : Addr} {n m : Nat}
    (firstBlock : CopyRange start mid source destination n)
    (suffix : CopyRange mid final (source + BitVec.ofNat 64 n) (destination + BitVec.ofNat 64 n) m)
    (fits : n + m < 2^64)
    (apart : ∀ i j, i < n + m → j < n + m →
      source + BitVec.ofNat 64 i ≠ destination + BitVec.ofNat 64 j) :
    CopyRange start final source destination (n + m) := by
  constructor
  · intro lane inside
    by_cases first : lane < n
    · have same := suffix.untouched (destination + BitVec.ofNat 64 lane) (by
        intro j place equal
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
        have offsets := copy_lane_injective destination (by omega) (by omega) equal
        omega)
      exact same.trans (firstBlock.copied lane first)
    · let k := lane - n
      have keep : n + k = lane := by omega
      have right : k < m := by omega
      have same := suffix.copied k right
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, keep] at same
      exact same.trans (firstBlock.untouched _ (fun j inFirst => apart lane j inside (by omega)))
  · intro addr outside
    have same := suffix.untouched addr (by
      intro j inside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact outside (n+j) (by omega))
    exact same.trans (firstBlock.untouched addr (fun j inside => outside j (by omega)))

end Rlp.ARM64
