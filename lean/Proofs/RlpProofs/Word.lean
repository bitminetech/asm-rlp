import RlpReference.Layout
import Proofs.ARM64.ImportedAccess

namespace Rlp.Layout
open Crypto.Baseline
abbrev WordAddress := BitVec 64

theorem word_byte (value : Nat) (index : Fin 8) (bound : value < 2 ^ 64) :
    (BitVec.ofNat 64 value).extractLsb' (8 * index.val) 8 =
      BitVec.ofNat 8 (value / 256 ^ index.val) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt bound, Nat.pow_mul]

theorem read_word_at {memory : Arm64.Memory} {base : WordAddress} {offset value : Nat}
    (word : WordAt (memory.read8) base offset value) :
    memory.read64 (base + BitVec.ofNat 64 offset) = BitVec.ofNat 64 value := by
  have lane (index : Fin 8) :
      memory.read8 (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 index.val) =
        (BitVec.ofNat 64 value).extractLsb' (8 * index.val) 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change memory.read8 (base + BitVec.ofNat 64 (offset + index.val)) = _
    rw [word.2 index]
    exact (word_byte value index word.1).symm
  have atIndex (i : Nat) (h : i < 8) :
      memory.read8 (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
        (BitVec.ofNat 64 value).extractLsb' (8 * i) 8 := lane ⟨i, h⟩
  simp only [Arm64.Memory.read64]
  rw [atIndex 0 (by decide), atIndex 1 (by decide), atIndex 2 (by decide),
    atIndex 3 (by decide), atIndex 4 (by decide), atIndex 5 (by decide),
    atIndex 6 (by decide), atIndex 7 (by decide)]
  simp only [Nat.reduceMul]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 56 = 48 + 8 by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 48 = 40 + 8 by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 40 = 32 + 8 by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 32 = 24 + 8 by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 24 = 16 + 8 by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 16 = 8 + 8 by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (show 8 = 0 + 8 by rfl),
    BitVec.extractLsb'_eq_self]

theorem write_word_at (memory : Arm64.Memory) (base : WordAddress) (offset value : Nat)
    (bound : value < 2 ^ 64) :
    WordAt (memory.write64 (base + BitVec.ofNat 64 offset) (BitVec.ofNat 64 value)).read8
      base offset value := by
  refine ⟨bound, fun index => ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, Crypto.ARM64.Imported.write64_byte]
  exact word_byte value index bound

end Rlp.Layout
