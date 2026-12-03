import RlpProofs.RISCV64.EncodeCopyMemory
import RlpProofs.Word

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Memory)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Layout

/-- Bytes written in one forward segment and a cell-level frame everywhere
outside that exact segment. -/
structure EncodePieceMemory (dest : Addr) (before after : Memory) (bytes : ByteArray) : Prop where
  bytesAt : BytesAt after.read8 dest 0 bytes
  preserves : ∀ a, (∀ i < bytes.size, a ≠ dest + BitVec.ofNat 64 i) → after.cells a = before.cells a

private theorem add_offset_inj (dest : Addr) {i j : Nat}
    (iFits : i < 2^64) (jFits : j < 2^64)
    (same : dest + BitVec.ofNat 64 i = dest + BitVec.ofNat 64 j) : i = j := by
  have words := congrArg (fun a => (a - dest).toNat) same
  simp only [BitVec.add_comm dest, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt iFits, Nat.mod_eq_of_lt jFits] at words
  exact words

theorem EncodePieceMemory.append {dest : Addr} {before middle after : Memory}
    {one two : ByteArray} (first : EncodePieceMemory dest before middle one)
    (second : EncodePieceMemory (dest + BitVec.ofNat 64 one.size) middle after two)
    (fits : one.size + two.size < 2^64) :
    EncodePieceMemory dest before after (one ++ two) := by
  have advance (j : Nat) :
      (dest + BitVec.ofNat 64 one.size) + BitVec.ofNat 64 j =
        dest + BitVec.ofNat 64 (one.size + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨i,inside⟩
    simp only [Nat.zero_add]
    by_cases here : i < one.size
    · have original : middle.read8 (dest + BitVec.ofNat 64 i) = one[i].toBitVec := by
        simpa only [Nat.zero_add] using first.bytesAt ⟨i,here⟩
      have kept := second.preserves (dest + BitVec.ofNat 64 i) (fun j valid same => by
        rw [advance] at same
        have eq := add_offset_inj dest (by omega) (by omega) same
        omega)
      rw [read8_of_cell _ kept, original, ByteArray.getElem_append_left here]
    · have part : i - one.size < two.size := by
        simp only [ByteArray.size_append] at inside
        omega
      have tail : after.read8 ((dest + BitVec.ofNat 64 one.size) +
          BitVec.ofNat 64 (i - one.size)) = two[i - one.size].toBitVec := by
        simpa only [Nat.zero_add] using second.bytesAt ⟨i-one.size,part⟩
      rw [advance, show one.size + (i - one.size) = i by omega] at tail
      rw [ByteArray.getElem_append_right (Nat.le_of_not_gt here)]
      exact tail
  · intro a outside
    apply Eq.trans (second.preserves a fun i hi => ?_) (first.preserves a fun i hi => ?_)
    · rw [advance]
      exact outside _ (by simp only [ByteArray.size_append]; omega)
    · exact outside i (by simp only [ByteArray.size_append]; omega)

#print axioms EncodePieceMemory.append

end Rlp.RISCV64
