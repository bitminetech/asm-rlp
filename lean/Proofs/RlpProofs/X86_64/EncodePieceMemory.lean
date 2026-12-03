import RlpProofs.X86_64.EncodeHeaderDigitRun
import RlpProofs.EncodedPrefix

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference

/-- One native writer emitted precisely the announced byte array and leaves
all addresses outside that local output extent intact. -/
structure PieceMemory (start : Val) (before after : Mem) (wire : ByteArray) : Prop where
  written : BytesAt after.read start 0 wire
  frame : ∀ a, ¬ copiedRange start wire.size a → after.read a = before.read a

theorem PieceMemory.singleton (before : Mem) (start : Val) (value : BitVec 8) :
    PieceMemory start before (before.write start value) ⟨#[UInt8.ofBitVec value]⟩ := by
  refine ⟨?_, ?_⟩
  · intro i
    have bound : i.val < 1 := i.isLt
    have index : i.val = 0 := by omega
    have eq : i = ⟨0, by change 0 < 1; omega⟩ := Fin.eq_of_val_eq index
    rw [eq]
    change (before.write start value).read (start + 0#64) = value
    rw [BitVec.add_zero, Mem.read_write_same]
  · intro a outside
    apply Mem.read_write_ne
    intro eq
    exact outside ⟨0, by change 0 < 1; omega, by simpa using eq⟩

private theorem prefix_append_index (base : Val) {i n j : Nat}
    (iBound : i < n) (sumBound : n + j < 2^64) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 (n + j) := by
  intro eq
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt sumBound] at values
  omega

/-- Compose two adjacent measured emission blocks. The suffix may be the
RLP length digits or the native payload copy. -/
theorem PieceMemory.append
    {start : Val} {before middle final : Mem} {head tail : ByteArray}
    (first : PieceMemory start before middle head)
    (second : PieceMemory (start + BitVec.ofNat 64 head.size) middle final tail)
    (fits : head.size + tail.size < 2^64) :
    PieceMemory start before final (head ++ tail) := by
  constructor
  · intro index
    obtain ⟨i, valid⟩ := index
    have available : i < head.size + tail.size := by simpa only [ByteArray.size_append] using valid
    rw [Nat.zero_add]
    by_cases inHead : i < head.size
    · have same : final.read (start + BitVec.ofNat 64 i) = middle.read (start + BitVec.ofNat 64 i) := by
        apply second.frame
        rintro ⟨j, inTail, eq⟩
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
        exact prefix_append_index start inHead (by omega) eq
      change final.read (start + BitVec.ofNat 64 i) = _
      rw [same, ByteArray.getElem_append_left inHead]
      simpa only [Nat.zero_add] using first.written ⟨i, inHead⟩
    · let j := i - head.size
      have inside : j < tail.size := by dsimp [j]; omega
      have same : head.size + j = i := by dsimp [j]; omega
      have value := second.written ⟨j, inside⟩
      change final.read (start + BitVec.ofNat 64 head.size + BitVec.ofNat 64 (0 + j)) = _ at value
      rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, same] at value
      change final.read (start + BitVec.ofNat 64 i) = _
      rw [ByteArray.getElem_append_right (by omega : head.size ≤ i)]
      exact value
  · intro a away
    have suffix : ¬ copiedRange (start + BitVec.ofNat 64 head.size) tail.size a := by
      rintro ⟨j, size, eq⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
      exact away ⟨head.size + j, by rw [ByteArray.size_append]; omega, eq⟩
    have prelude : ¬ copiedRange start head.size a := by
      rintro ⟨i, size, eq⟩
      exact away ⟨i, by rw [ByteArray.size_append]; omega, eq⟩
    exact (second.frame a suffix).trans (first.frame a prelude)

theorem HeaderWritten.full_piece {start : Val} {before after : Mem} {width value : Nat}
    (digits : HeaderWritten start before after width value width) :
    PieceMemory start before after ⟨(EthLib.Base.ByteOrder.toBE width value).toArray⟩ := by
  have size : (⟨(EthLib.Base.ByteOrder.toBE width value).toArray⟩ : ByteArray).size = width := by
    change (EthLib.Base.ByteOrder.toBE width value).toArray.size = width
    simp
  constructor
  · intro i
    have fits : i.val < width := by have := i.isLt; omega
    have showByte := bigEndianDigit_ref width value i.val fits
    change after.read (start + BitVec.ofNat 64 (0 + i.val)) = _
    rw [Nat.zero_add, digits.bytes i.val fits]
    exact showByte.symm
  · intro a no
    exact digits.frame a (fun ⟨i, inside, eq⟩ => no ⟨i, by rw [size]; exact inside, eq⟩)

theorem CopyPrefix.full_piece {start src : Val} {before after : Mem} {payload : ByteArray}
    (body : CopyPrefix src start before after payload.size)
    (source : BytesAt before.read src 0 payload) :
    PieceMemory start before after payload := by
  refine ⟨?_, body.frame⟩
  intro i
  change after.read (start + BitVec.ofNat 64 (0 + i.val)) = _
  rw [Nat.zero_add, body.copied i.val i.isLt]
  simpa only [Nat.zero_add] using source i

theorem PieceMemory.at_cursor {before after : Mem} {output : Region} {prefixLength : Nat}
    {wire : ByteArray} (piece : PieceMemory (output.base + BitVec.ofNat 64 (24 + prefixLength)) before after wire) :
    BytesAt after.read output.base (24 + prefixLength) wire ∧
      ∀ a, (∀ lane, lane < wire.size →
        a ≠ output.base + BitVec.ofNat 64 (24 + prefixLength + lane)) → after.read a = before.read a := by
  constructor
  · intro i
    have next := piece.written i
    change after.read (output.base + BitVec.ofNat 64 (24 + prefixLength) + BitVec.ofNat 64 (0 + i.val)) = _ at next
    simpa only [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add] using next
  · intro a retained
    apply piece.frame
    rintro ⟨i, within, addr⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at addr
    exact retained i within addr

end Rlp.X86_64
