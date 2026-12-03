import RlpProofs.ARM64.EncodeEntryFacts
import RlpProofs.ARM64.EncodeSizeFrame

namespace Rlp.ARM64
open Crypto.ARM64.Imported

private theorem saved_word_read (m : Arm64.Memory) (base : Addr) (off : Nat) (value : Addr) :
    (m.write64 (base + BitVec.ofNat 64 off) value).read64 (base + BitVec.ofNat 64 off) = value := by
  simpa only [BitVec.ofNat_toNat] using
    Rlp.Layout.read_word_at (Rlp.Layout.write_word_at m base off value.toNat value.isLt)

private theorem saved_word_other (m : Arm64.Memory) (base : Addr) (read write : Nat) (value : Addr)
    (r : read+8 ≤ 48) (w : write+8 ≤ 48) (apart : read+8 ≤ write ∨ write+8 ≤ read) :
    (m.write64 (base + BitVec.ofNat 64 write) value).read64 (base + BitVec.ofNat 64 read) =
      m.read64 (base + BitVec.ofNat 64 read) := by
  apply encode_size_saved_word_agrees
  intro i room
  apply read8_write64_outside_ne
  intro j equal
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at equal
  have same := congrArg BitVec.toNat equal
  have jRoom := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show read+i < 2^64 by omega),
    Nat.mod_eq_of_lt (show write+j.val < 2^64 by omega)] at same
  omega

set_option maxHeartbeats 1000000 in
/-- All six architectural nonvolatile slots retain their exact entry words
through the prologue stores. -/
theorem encode_saved_words (m : Arm64.Memory) (base x29 x30 x19 x20 x21 x22 : Addr) :
    let saved := encodeFrameMemory m base x29 x30 x19 x20 x21 x22
    saved.read64 base = x29 ∧ saved.read64 (base+8#64) = x30 ∧
      saved.read64 (base+16#64) = x19 ∧ saved.read64 (base+24#64) = x20 ∧
      saved.read64 (base+32#64) = x21 ∧ saved.read64 (base+40#64) = x22 := by
  let low := encodeSizeFrameWords m base x29 x30 x19 x20
  let fifth := low.write64 (base + BitVec.ofNat 64 32) x21
  let last := fifth.write64 (base + BitVec.ofNat 64 40) x22
  have original := encode_size_frame_words m base x29 x30 x19 x20
  have preserved (i : Nat) (fits : i+8 ≤ 32) :
      last.read64 (base + BitVec.ofNat 64 i) = low.read64 (base + BitVec.ofNat 64 i) :=
    (saved_word_other fifth base i 40 x22 (by omega) (by decide) (.inl (by omega))).trans
      (saved_word_other low base i 32 x21 (by omega) (by decide) (.inl fits))
  have w29 : last.read64 base = x29 := by
    have same := preserved 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at same
    exact same.trans original.1
  have w30 : last.read64 (base + 8#64) = x30 :=
    (preserved 8 (by decide)).trans original.2.1
  have w19 : last.read64 (base + 16#64) = x19 :=
    (preserved 16 (by decide)).trans original.2.2.1
  have w20 : last.read64 (base + 24#64) = x20 :=
    (preserved 24 (by decide)).trans original.2.2.2
  have w21 : last.read64 (base + 32#64) = x21 :=
    (saved_word_other fifth base 32 40 x22 (by decide) (by decide) (.inl (by decide))).trans
      (saved_word_read low base 32 x21)
  have w22 : last.read64 (base + 40#64) = x22 := saved_word_read fifth base 40 x22
  have same : encodeFrameMemory m base x29 x30 x19 x20 x21 x22 = last := by
    simp [encodeFrameMemory, writePair, encodeSizeFrameWords, last, fifth, low, BitVec.add_assoc] <;> rfl
  dsimp only
  rw [same]
  exact ⟨w29,w30,w19,w20,w21,w22⟩

end Rlp.ARM64
