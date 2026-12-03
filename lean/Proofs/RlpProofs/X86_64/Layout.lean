import RlpProofs.X86_64.Native

namespace Rlp.X86_64

open Rlp.Layout X86

private theorem readN_bit (mem : Mem) (address : Val) (count index : Nat) (indexBound : index < 64) :
    (mem.readN address count).getLsbD index =
      if index / 8 < count then
        (mem.read (address + BitVec.ofNat 64 (index / 8))).getLsbD (index % 8)
      else false := by
  induction count generalizing address index with
  | zero => simp [Mem.readN]
  | succ count ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases low : index < 8
    · have division : index / 8 = 0 := by omega
      have residue : index % 8 = index := by omega
      simp [division, residue, low, indexBound]
    · have division : (index - 8) / 8 + 1 = index / 8 := by omega
      have residue : (index - 8) % 8 = index % 8 := by omega
      have pair : index / 8 < count + 1 ↔ (index - 8) / 8 < count := by omega
      have addr : address + 1 + BitVec.ofNat 64 ((index - 8) / 8) =
          address + BitVec.ofNat 64 (index / 8) := by
        rw [← division, BitVec.ofNat_add, BitVec.add_assoc]
        congr 1
        exact BitVec.add_comm _ _
      rw [ih _ _ (by omega), addr]
      simp [residue, pair, low, indexBound, show 8 ≤ index by omega]

/-- The pinned x86-64 little-endian word read implements the portable ABI's
eight-byte representation. -/
theorem read_word_at {mem : Mem} {base : Val} {offset value : Nat}
    (word : WordAt mem.read base offset value) :
    mem.readSize .q (base + BitVec.ofNat 64 offset) = BitVec.ofNat 64 value := by
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  change (mem.readN _ 8).getLsbD index = _
  rw [readN_bit _ _ _ _ bound, if_pos (by omega)]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [word.2 ⟨index / 8, by omega⟩]
  have indexing : 8 * (index / 8) + index % 8 = index := by omega
  simp only [BitVec.getLsbD_ofNat]
  have lane : index % 8 < 8 := by omega
  simp only [decide_eq_true_eq.mpr lane, Bool.true_and, decide_eq_true_eq.mpr bound]
  change (value / (2 ^ 8) ^ (index / 8)).testBit (index % 8) = _
  rw [← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, indexing]

end Rlp.X86_64
