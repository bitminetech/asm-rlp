import RlpReference.Layout

namespace Rlp.Layout
open Rlp.Reference

private theorem public_leaf_length {rs : Array Record} {a b : ByteArray}
    (same : SameEncodingShape rs a b) {r : Record} (member : r ∈ rs) (kind : r.kind = .bytes) :
    leafLength a r.offset r.length = leafLength b r.offset r.length := by
  by_cases one : r.length = 1
  · have low := same.2 r member kind one
    by_cases below : a[r.offset]! < 0x80
    · simp [leafLength, one, below, low.mp below]
    · have high : ¬ b[r.offset]! < 0x80 := fun h => below (low.mpr h)
      simp [leafLength, one, below, high]
  · simp [leafLength, one]

private theorem public_measureFrom {rs : Array Record} {a b : ByteArray}
    (same : SameEncodingShape rs a b) (i : Nat) (bound : i ≤ rs.size) (acc : Array Nat) :
    measureFrom rs a i acc = measureFrom rs b i acc := by
  induction i generalizing acc with
  | zero => rfl
  | succ i ih =>
    have inside : i < rs.size := by omega
    have member : recordAt rs i ∈ rs := by
      simpa [recordAt, Array.getElem?_eq_getElem inside] using Array.getElem_mem (xs := rs) inside
    have step : recordLength rs a i (fun j => acc[j]?.getD 0) =
        recordLength rs b i (fun j => acc[j]?.getD 0) := by
      cases kind : (recordAt rs i).kind with
      | bytes => exact (by simpa [recordLength,kind] using public_leaf_length same member kind)
      | list => simp [recordLength, kind]
    simp only [measureFrom, step]
    exact ih (by omega) _

/-- All scratch lengths are public, including earlier slots written before an overflow. -/
theorem public_lengths {rs : Array Record} {a b : ByteArray} (same : SameEncodingShape rs a b) :
    lengths rs a = lengths rs b :=
  public_measureFrom same rs.size (Nat.le_refl _) _

theorem public_measure {rs : Array Record} {a b : ByteArray} (same : SameEncodingShape rs a b)
    (scratch : Nat) : rlp_measure rs a scratch = rlp_measure rs b scratch := by
  simp [rlp_measure, public_lengths same]

theorem public_encode_size {rs : Array Record} {a b : ByteArray} (same : SameEncodingShape rs a b)
    (scratch : Nat) : rlp_encode_size rs a scratch = rlp_encode_size rs b scratch := by
  simp [rlp_encode_size, public_measure same]

private theorem encode_observation {rs : Array Record} {a : ByteArray} (wf : WellFormed rs a)
    (scratch capacity : Nat) : (rlp_encode rs a scratch capacity).map ByteArray.size =
      if scratch < scratchSize rs.size then .error .bufferTooSmall
      else if 24 + subtreeLength rs a 0 ≥ wordLimit then .error .lengthOverflow
      else if capacity < 24 + subtreeLength rs a 0 then .error .bufferTooSmall
      else .ok (subtreeLength rs a 0) := by
  by_cases short : scratch < scratchSize rs.size
  · simp [short, rlp_encode, rlp_encode_size, measure_short rs a scratch short, Except.map, bind, Except.bind]
  have exactSize := encode_size_exact rs a scratch (by omega)
  change rlp_encode_size rs a scratch = (if 24+subtreeLength rs a 0 ≥ wordLimit then .error .lengthOverflow else .ok (24+subtreeLength rs a 0)) at exactSize
  by_cases overflow : 24+subtreeLength rs a 0 ≥ wordLimit
  · simp [short, overflow, rlp_encode, exactSize, Except.map, bind, Except.bind]
  by_cases small : capacity < 24+subtreeLength rs a 0
  · simp [short, overflow, small, rlp_encode, exactSize, Except.map, bind, Except.bind, throw, MonadExceptOf.throw]
  obtain ⟨bytes, success, _, size⟩ := encode_complete wf scratch capacity (by omega) (by omega) (by omega)
  simp [short, overflow, small, success, size, Except.map]

/-- A successful encode may disclose the requested bytes. Its status and payload
length on all paths are determined by public inputs. -/
theorem public_encode_observation {rs : Array Record} {a b : ByteArray}
    (same : SameEncodingShape rs a b) (validA : WellFormed rs a) (validB : WellFormed rs b)
    (scratch capacity : Nat) :
    (rlp_encode rs a scratch capacity).map ByteArray.size =
      (rlp_encode rs b scratch capacity).map ByteArray.size := by
  rw [encode_observation validA, encode_observation validB]
  simp [subtreeLength, public_lengths same]

end Rlp.Layout
