import RlpProofs.RISCV64.EncodeShortPrefix
import RlpProofs.RISCV64.EncodeCopyFinish
import RlpReference.Layout

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside read8_of_cell)
open Rlp.Layout

def encodeShortBodyBytes (data : ByteArray) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (0x80 + data.size)] ++ data

theorem encode_short_body (s : CPU) {base : Addr} {data : ByteArray}
    (pc : s.pc = Routine.encode.address base + 0x92#64)
    (short : data.size < 56) (length : s.reg 14#5 = BitVec.ofNat 64 data.size)
    (input : BytesAt s.mem.read8 (s.reg 15#5) 0 data)
    (separated : ∀ i < data.size, ∀ j < 1 + data.size,
      s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j) :
    ∃ rows out, ControlPath .encode base s rows out ∧
      rows.length ≤ 6 + 6*data.size ∧ out.pc = Routine.encode.address base + 0x138#64 ∧
      out.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 (data.size + 1) ∧
      (∀ r : Reg, r ∉ [5#5,10#5,14#5,15#5] → out.reg r = s.reg r) ∧
      BytesAt out.mem.read8 (s.reg 10#5) 0 (encodeShortBodyBytes data) ∧
      (∀ addr, (∀ i < 1 + data.size, addr ≠ s.reg 10#5 + BitVec.ofNat 64 i) →
        out.mem.cells addr = s.mem.cells addr) ∧
      rows = positionRows s EncodeShortPrefix.bytes.sites ++
        encodeCopyFinishTrace data.size (applySites s EncodeShortPrefix.bytes.sites) := by
  let mode := EncodeShortPrefix.bytes
  let next := applySites s mode.sites
  have enter : s.pc = Routine.encode.address base + BitVec.ofNat 64 mode.offset := pc
  have front := mode.control s enter
  obtain ⟨joins, dst, mem⟩ := mode.effects s enter length
  have src : next.reg 15#5 = s.reg 15#5 := mode.keeps _ _ (by decide)
  have len : next.reg 14#5 = BitVec.ofNat 64 data.size := (mode.keeps _ _ (by decide)).trans length
  have distinct : ∀ i < data.size, ∀ j < data.size,
      next.reg 15#5 + BitVec.ofNat 64 i ≠ next.reg 10#5 + BitVec.ofNat 64 j := by
    intro i hi j hj
    change _ ≠ (applySites s mode.sites).reg 10#5 + BitVec.ofNat 64 j
    rw [src, dst, encoder_byte_offset_succ]
    exact separated i hi (j+1) (by omega)
  obtain ⟨later, out, tailPath, count, leaves, cursor, _, fixed, copied, frame, observed⟩ :=
    encode_copy_finish data.size next (by omega) len joins distinct
  have dstOffset (i : Nat) : next.reg 10#5 + BitVec.ofNat 64 i =
      s.reg 10#5 + BitVec.ofNat 64 (i+1) := by
    change (applySites s mode.sites).reg 10#5 + _ = _
    rw [dst, encoder_byte_offset_succ]
  have original (i : Nat) (inside : i < data.size) :
      next.mem.read8 (next.reg 15#5 + BitVec.ofNat 64 i) = s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 i) := by
    change (applySites s mode.sites).mem.read8 (next.reg 15#5 + BitVec.ofNat 64 i) = _
    rw [src, mem, read8_write8]
    have notHeader := separated i inside 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at notHeader
    rw [if_neg notHeader]
  refine ⟨_, out, front.append tailPath, ?_, leaves, ?_, ?_, ?_, ?_, by rw [observed]⟩
  · simp only [List.length_append]
    have h : (positionRows s mode.sites).length = 4 := rfl
    omega
  · rw [cursor, dstOffset]
  · intro r stable
    exact (fixed r stable).trans (mode.keeps s r (fun touch => stable (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at touch ⊢
      rcases touch with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e))))
  · intro i
    have inRange : i.val < 1 + data.size := by
      simpa [encodeShortBodyBytes, ByteArray.size_append] using i.isLt
    change out.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 (0 + i.val)) =
      (encodeShortBodyBytes data)[i.val].toBitVec
    rw [Nat.zero_add]
    by_cases first : i.val = 0
    · have untouched : out.mem.cells (s.reg 10#5) = next.mem.cells (s.reg 10#5) := by
        apply frame
        intro j hj
        rw [dstOffset]
        exact encoder_positive_offset_ne_zero _ _ (by omega) (by omega)
      have header : out.mem.read8 (s.reg 10#5) = BitVec.ofNat 8 (data.size + mode.tag) := by
        rw [read8_of_cell _ untouched]
        change (applySites s mode.sites).mem.read8 (s.reg 10#5) = _
        rw [mem, read8_write8, if_pos rfl]
      have here : s.reg 10#5 + BitVec.ofNat 64 i.val = s.reg 10#5 := by
        rw [first, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [here, header]
      have tag : data.size + mode.tag = 0x80 + data.size := Nat.add_comm _ _
      rw [tag]
      unfold encodeShortBodyBytes
      rw [ByteArray.getElem_append_left (by change i.val < 1; omega)]
      simp [first, BitVec.ofNat_add] <;> rfl
    · let j := i.val - 1
      have jIn : j < data.size := by dsimp [j]; omega
      have addr : i.val = j+1 := by dsimp [j]; omega
      have value := (copied j jIn).trans (original j jIn)
      rw [dstOffset j, ← addr] at value
      have expected := input ⟨j,jIn⟩
      simp only [Nat.zero_add] at expected
      rw [value, expected]
      congr 1
      unfold encodeShortBodyBytes
      rw [ByteArray.getElem_append_right (by change 1 ≤ i.val; omega)]
      rfl
  · intro addr outside
    have before : addr ≠ s.reg 10#5 := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by omega)
    have after : ∀ j < data.size, addr ≠ next.reg 10#5 + BitVec.ofNat 64 j := by
      intro j within
      rw [dstOffset]
      exact outside (j+1) (by omega)
    exact (frame addr after).trans (by
      change (applySites s mode.sites).mem.cells addr = _
      rw [mem]
      exact cells_write8_outside _ _ _ _ before)

#print axioms encode_short_body

end Rlp.RISCV64
