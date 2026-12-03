import RlpProofs.X86_64.Native
import X86.Effects

namespace Rlp.X86_64

open Rlp.Layout X86

private theorem abiByte (value index : Nat) (bound : value < 2 ^ 64) :
    ((BitVec.ofNat 64 value >>> (8 * index)).setWidth 8) =
      BitVec.ofNat 8 (value / 256 ^ index) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt bound]
  change value / 2 ^ (8 * index) % 2 ^ 8 = value / (2 ^ 8) ^ index % 2 ^ 8
  rw [Nat.pow_mul]

/-- The pinned x86-64 little-endian word read implements the portable ABI's
eight-byte representation. -/
theorem read_word_at {mem : Mem} {base : Val} {offset value : Nat}
    (word : WordAt mem.read base offset value) :
    mem.readSize .q (base + BitVec.ofNat 64 offset) = BitVec.ofNat 64 value := by
  have lane (index : Nat) (bound : index < 8) :
      mem.read (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 index) =
        ((BitVec.ofNat 64 value >>> (8 * index)).setWidth 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (word.2 ⟨index, bound⟩).trans (abiByte value index word.1).symm
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  change (mem.readN _ 8).getLsbD index = _
  rw [readN_bytes mem 8 _ _ lane index]
  simp [bound]

/-- A single x86-64 word store establishes the portable ABI representation at
the specified address. -/
theorem write_word_at (mem : Mem) (base : Val) (offset value : Nat)
    (bound : value < 2 ^ 64) :
    WordAt (mem.writeSize .q (base + BitVec.ofNat 64 offset) (BitVec.ofNat 64 value)).read
      base offset value := by
  refine ⟨bound, fun index => ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  change (mem.writeN (base + BitVec.ofNat 64 offset) (BitVec.ofNat 64 value) 8).read
    (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 index.val) = _
  rw [writeN_in _ _ _ _ _ index.isLt (by decide)]
  exact abiByte value index.val bound

end Rlp.X86_64
