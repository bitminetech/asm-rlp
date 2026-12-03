import RlpProofs.ARM64.EncodeHeaderStore
import RlpProofs.EncodeStream

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference
open Crypto.Baseline (Region)

/-- Every byte already emitted is the corresponding machine byte at the
ABI payload offset. The protected writer leaves the remainder intact. -/
structure EncodedPrefix (initial current : Arm64.Memory) (output : Region)
    (records : Array Record) (data : ByteArray) (processed : Nat) : Prop where
  inside : processed ≤ records.size
  written : BytesAt current.read8 output.base 24
    (wireSpan (wirePiece records data) 0 processed)
  retained : ∀ a, (∀ lane, lane < (wireSpan (wirePiece records data) 0 processed).size →
    a ≠ output.base + BitVec.ofNat 64 (24 + lane)) → current.read8 a = initial.read8 a

theorem EncodedPrefix.start (memory : Arm64.Memory) (output : Region) (records : Array Record)
    (data : ByteArray) : EncodedPrefix memory memory output records data 0 := by
  exact ⟨Nat.zero_le _, by intro i; have h := i.isLt; simp [wireSpan] at h, fun _ _ => rfl⟩

/-- Advance the native output invariant after a complete record emitter.
The caller bounds the entire emitted extent before changing any output byte. -/
theorem EncodedPrefix.append {orig curr after : Arm64.Memory} {output : Region}
    {records : Array Record} {data : ByteArray} {i : Nat}
    (prefixState : EncodedPrefix orig curr output records data i) (inside : i < records.size)
    (fit : 24 + (wireSpan (wirePiece records data) 0 (i+1)).size < 2^64)
    (emitted : BytesAt after.read8 output.base (24 + (wireSpan (wirePiece records data) 0 i).size)
      (wirePiece records data i))
    (retained : ∀ a, (∀ k, k < (wirePiece records data i).size →
      a ≠ output.base + BitVec.ofNat 64 (24 + (wireSpan (wirePiece records data) 0 i).size + k)) →
      after.read8 a = curr.read8 a) :
    EncodedPrefix orig after output records data (i+1) := by
  let older := wireSpan (wirePiece records data) 0 i
  let piece := wirePiece records data i
  have step : wireSpan (wirePiece records data) 0 (i+1) = older ++ piece := by
    simpa only [Nat.zero_add] using wireSpan_next (wirePiece records data) 0 i
  have space : 24 + (older.size + piece.size) < 2^64 := by rwa [step, ByteArray.size_append] at fit
  refine ⟨by omega, ?_, ?_⟩
  · rw [step]
    intro lane
    obtain ⟨j, avail⟩ := lane
    have bound : j < older.size + piece.size := by simpa only [ByteArray.size_append] using avail
    by_cases writtenBefore : j < older.size
    · have equal : after.read8 (output.base + BitVec.ofNat 64 (24 + j)) =
          curr.read8 (output.base + BitVec.ofNat 64 (24 + j)) := by
        apply retained
        intro k new same
        change k < piece.size at new
        change output.base + BitVec.ofNat 64 (24 + j) =
          output.base + BitVec.ofNat 64 (24 + older.size + k) at same
        have equation := congrArg BitVec.toNat ((BitVec.add_right_inj output.base).mp same)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 24 + j < 2^64 by omega),
          Nat.mod_eq_of_lt (show 24 + older.size + k < 2^64 by omega)] at equation
        omega
      change after.read8 (output.base + BitVec.ofNat 64 (24 + j)) = _
      rw [equal, ByteArray.getElem_append_left writtenBefore]
      exact prefixState.written ⟨j, writtenBefore⟩
    · let k := j - older.size
      have suffix : k < piece.size := by dsimp [k]; omega
      have address : 24 + older.size + k = 24 + j := by dsimp [k]; omega
      change after.read8 (output.base + BitVec.ofNat 64 (24 + j)) = _
      rw [ByteArray.getElem_append_right (by omega : older.size ≤ j), ← address]
      exact emitted ⟨k, suffix⟩
  · intro a outside
    have none (lane : Nat) (fits : lane < older.size + piece.size) :
        a ≠ output.base + BitVec.ofNat 64 (24 + lane) := outside lane (by rwa [step, ByteArray.size_append])
    exact (retained a (fun k h => by
      change k < piece.size at h
      rw [Nat.add_assoc]
      exact none (older.size + k) (by omega))).trans
      (prefixState.retained a (fun k h => by
        change k < older.size at h
        exact none k (by omega)))

/-- When the forward traversal reaches the record count, its native byte
stores and the preinstalled public header satisfy the portable output layout. -/
theorem EncodedPrefix.completed {orig current : Arm64.Memory} {output : Region}
    {records : Array Record} {data : ByteArray} {scratch : Nat}
    (all : EncodedPrefix orig current output records data records.size)
    (wf : WellFormed records data) (room : scratchSize records.size ≤ scratch)
    (fits : 24 + subtreeLength records data 0 < wordLimit)
    (capacity : 24 + subtreeLength records data 0 ≤ output.bytes)
    (sized : Sized orig.read8 output)
    (off : WordAt orig.read8 output.base 8 24)
    (len : WordAt orig.read8 output.base 16 (subtreeLength records data 0)) :
    ∃ wire, rlp_encode records data scratch output.bytes = .ok wire ∧
      ByteListAt current.read8 output 24 wire := by
  obtain ⟨encoded, size⟩ := encode_stream wf scratch output.bytes room fits capacity
  let wire := wireSpan (wirePiece records data) 0 records.size
  have untouched {offset value : Nat} (before : WordAt orig.read8 output.base offset value)
      (inHeader : offset + 8 ≤ 24) : WordAt current.read8 output.base offset value := by
    refine ⟨before.1, fun lane => ?_⟩
    have beforePayload : offset + lane.val < 24 := by have := lane.isLt; omega
    have same := all.retained (output.base + BitVec.ofNat 64 (offset + lane.val)) (by
      intro i hi eq
      have hi' : i < subtreeLength records data 0 := by rwa [size] at hi
      have eqNat := congrArg BitVec.toNat ((BitVec.add_right_inj output.base).mp eq)
      have p0 : offset + lane.val < 2^64 := by omega
      have p1 : 24 + i < 2^64 := by unfold wordLimit at fits; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p0, Nat.mod_eq_of_lt p1] at eqNat
      omega)
    exact same.trans (before.2 lane)
  refine ⟨wire, encoded, ⟨⟨⟨sized.1, sized.2.1, sized.2.2.1,
    untouched sized.2.2.2 (by decide)⟩, by decide, by decide, ?_,
    untouched off (by decide), ?_⟩, all.written⟩⟩
  · simpa only [wire, size, Nat.one_mul, Nat.mul_one] using capacity
  · simpa only [wire, size] using untouched len (by decide)

end Rlp.ARM64
