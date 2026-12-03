import RlpProofs.ARM64.EncodeSizeCall
import Proofs.ARM64.ImportedPaddingSuffix

namespace Rlp.ARM64

open Crypto.ARM64.Imported

/-- Stack contents after the wrapper's two register-pair stores. -/
def encodeSizeFrameWords (m : Arm64.Memory) (stack x29 x30 x19 x20 : Addr) : Arm64.Memory :=
  let lower := (m.write64 (stack + BitVec.ofNat 64 0) x29).write64 (stack + BitVec.ofNat 64 8) x30
  let upper := lower.write64 (stack + BitVec.ofNat 64 16) x19
  upper.write64 (stack + BitVec.ofNat 64 24) x20

private theorem read_written_word (m : Arm64.Memory) (stack : Addr) (off : Nat) (value : Addr) :
    (m.write64 (stack + BitVec.ofNat 64 off) value).read64 (stack + BitVec.ofNat 64 off) = value := by
  simpa only [BitVec.ofNat_toNat] using
    Rlp.Layout.read_word_at (Rlp.Layout.write_word_at m stack off value.toNat value.isLt)

theorem encode_size_saved_word_agrees {m n : Arm64.Memory} {addr : Addr}
    (same : ∀ i, i < 8 → m.read8 (addr + BitVec.ofNat 64 i) = n.read8 (addr + BitVec.ofNat 64 i)) :
    m.read64 addr = n.read64 addr := by
  simp only [Arm64.Memory.read64, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

private theorem read_unwritten_word (m : Arm64.Memory) (stack : Addr) (read write : Nat) (value : Addr)
    (validRead : read + 8 ≤ 32) (validWrite : write + 8 ≤ 32)
    (disjoint : read + 8 ≤ write ∨ write + 8 ≤ read) :
    (m.write64 (stack + BitVec.ofNat 64 write) value).read64 (stack + BitVec.ofNat 64 read) =
      m.read64 (stack + BitVec.ofNat 64 read) := by
  apply encode_size_saved_word_agrees
  intro i iFits
  apply read8_write64_outside_ne
  intro j equal
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at equal
  have natEqual := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show read + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show write + j.val < 2^64 by have := j.isLt; omega)] at natEqual
  have := j.isLt
  omega

theorem encode_size_frame_words (m : Arm64.Memory) (stack x29 x30 x19 x20 : Addr) :
    let saved := encodeSizeFrameWords m stack x29 x30 x19 x20
    saved.read64 stack = x29 ∧ saved.read64 (stack + 8#64) = x30 ∧
      saved.read64 (stack + 16#64) = x19 ∧ saved.read64 (stack + 24#64) = x20 := by
  let m0 := m.write64 (stack + BitVec.ofNat 64 0) x29
  let m8 := m0.write64 (stack + BitVec.ofNat 64 8) x30
  let m16 := m8.write64 (stack + BitVec.ofNat 64 16) x19
  let m24 := m16.write64 (stack + BitVec.ofNat 64 24) x20
  have low : m24.read64 (stack + BitVec.ofNat 64 0) = x29 :=
    (read_unwritten_word m16 stack 0 24 x20 (by decide) (by decide) (by decide)).trans
      ((read_unwritten_word m8 stack 0 16 x19 (by decide) (by decide) (by decide)).trans
      ((read_unwritten_word m0 stack 0 8 x30 (by decide) (by decide) (by decide)).trans
      (read_written_word m stack 0 x29)))
  have link : m24.read64 (stack + BitVec.ofNat 64 8) = x30 :=
    (read_unwritten_word m16 stack 8 24 x20 (by decide) (by decide) (by decide)).trans
      ((read_unwritten_word m8 stack 8 16 x19 (by decide) (by decide) (by decide)).trans
      (read_written_word m0 stack 8 x30))
  have arg : m24.read64 (stack + BitVec.ofNat 64 16) = x19 :=
    (read_unwritten_word m16 stack 16 24 x20 (by decide) (by decide) (by decide)).trans
      (read_written_word m8 stack 16 x19)
  have out : m24.read64 (stack + BitVec.ofNat 64 24) = x20 :=
    read_written_word m16 stack 24 x20
  exact ⟨by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using low, link, arg, out⟩

theorem encode_size_frame_outside (m : Arm64.Memory) (stack x29 x30 x19 x20 addr : Addr)
    (outside : ∀ lane, lane < 32 → addr ≠ stack + BitVec.ofNat 64 lane) :
    (encodeSizeFrameWords m stack x29 x30 x19 x20).read8 addr = m.read8 addr := by
  unfold encodeSizeFrameWords
  have far (offset : Nat) (fits : offset + 8 ≤ 32) (j : Fin 8) :
      addr ≠ (stack + BitVec.ofNat 64 offset) + BitVec.ofNat 64 j.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside _ (by have := j.isLt; omega)
  rw [read8_write64_outside_ne _ _ _ _ (far 24 (by decide)),
    read8_write64_outside_ne _ _ _ _ (far 16 (by decide)),
    read8_write64_outside_ne _ _ _ _ (far 8 (by decide)),
    read8_write64_outside_ne _ _ _ _ (far 0 (by decide))]

theorem encode_size_frame_readable (m : Arm64.Memory) (stack x29 x30 x19 x20 addr : Addr)
    (n : Nat) (readable : m.canRead addr n = true) :
    (encodeSizeFrameWords m stack x29 x30 x19 x20).canRead addr n = true := by
  unfold encodeSizeFrameWords
  apply canRead_write64
  apply canRead_write64
  apply canRead_write64
  apply canRead_write64
  exact readable

theorem encode_size_frame_writable (m : Arm64.Memory) (stack x29 x30 x19 x20 addr : Addr)
    (n : Nat) :
    (encodeSizeFrameWords m stack x29 x30 x19 x20).canWrite addr n = m.canWrite addr n := by
  simp only [encodeSizeFrameWords, canWrite_write64]

end Rlp.ARM64
