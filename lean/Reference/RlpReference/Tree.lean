import RlpReference.Measure

namespace Rlp.Reference

open EthLib.Serialization.Rlp

/-- Interpret a pre-order subtree according to its record span. A list's
offset and byte-length fields are deliberately unused. -/
def itemAt (records : Array Record) (data : ByteArray) (i : Nat) : Item :=
  if _h : i < records.size then
    let r := recordAt records i
    match r.kind with
    | .bytes => .bytes (data.extract r.offset (r.offset + r.length))
    | .list => .list ((childrenOf records i).attach.map fun j => itemAt records data j.val)
  else .list []
termination_by records.size - i
decreasing_by have := (childIndices_bounds records _ _ j.val j.property).1; omega

def subtreeLength (rs : Array Record) (data : ByteArray) (i : Nat) : Nat :=
  (lengths rs data)[i]?.getD 0

theorem subtreeLength_eq (rs : Array Record) (data : ByteArray) (i : Nat) (h : i < rs.size) :
    subtreeLength rs data i = recordLength rs data i (subtreeLength rs data) := by
  unfold subtreeLength
  rw [lengths_recurrence _ _ _ h]
  rfl

theorem prefix_exact (k : PayloadKind) (n : Nat) (fits : n < wordLimit) :
    ∃ p, lengthPrefix k n = .ok p ∧ p.size = prefixSize n := by
  by_cases short : n < 56
  · unfold lengthPrefix
    rw [if_pos short]
    refine ⟨_, rfl, ?_⟩
    rw [prefixSize, if_pos short]
    rfl
  · have nz : n ≠ 0 := by omega
    unfold lengthPrefix
    rw [if_neg short, if_pos (show n < 2^64 from fits)]
    refine ⟨_, rfl, ?_⟩
    rw [ByteArray.size_append, prefixSize, if_neg short]
    change 1 + (EthLib.Base.ByteOrder.toBE (EthLib.Base.ByteOrder.byteLength n) n).toArray.size = _
    rw [Vector.size_toArray, EthLib.Base.ByteOrder.byteLength, if_neg nz]
    omega

private theorem leaf_is_low (data : ByteArray) (off len : Nat) (fits : off+len ≤ data.size) :
    isSingleLowByte (data.extract off (off+len)) =
      (decide (len = 1) && decide (data[off]! < 0x80)) := by
  have leafSize : (data.extract off (off+len)).size = len := by
    simp [ByteArray.size_extract, Nat.min_eq_left fits]
  unfold isSingleLowByte
  split
  next single =>
    have one : len = 1 := by omega
    have inData : off < data.size := by omega
    simp only [one, decide_true, Bool.true_and, ByteArray.getElem_extract, Nat.add_zero,
      getElem!_pos data off inData]
  next other => simp [show len ≠ 1 by omega]

private theorem subrange_leaf (data : ByteArray) (off len : Nat) (fits : off+len ≤ data.size)
    (representable : leafLength data off len < wordLimit) :
    ∃ b, encodeBytes (data.extract off (off+len)) = .ok b ∧ b.size = leafLength data off len := by
  let payload := data.extract off (off+len)
  have leafSize : payload.size = len := by simp [payload, ByteArray.size_extract, Nat.min_eq_left fits]
  have eq := leaf_is_low data off len fits
  change isSingleLowByte payload = _ at eq
  change ∃ b, encodeBytes payload = .ok b ∧ _
  by_cases low : (decide (len = 1) && decide (data[off]! < 0x80)) = true
  · have one : len = 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp low).1
    exact ⟨payload, by simp [encodeBytes, eq, low], by rw [leafLength, if_pos low, leafSize, one]⟩
  · have small : len < wordLimit := by
      simp only [leafLength, if_neg low] at representable
      omega
    obtain ⟨p, pre, plen⟩ := prefix_exact .bytes len small
    refine ⟨p ++ payload, ?_, ?_⟩
    · simp [encodeBytes, eq, low, leafSize, pre, bind, pure, Except.bind, Except.pure]
    · simp only [ByteArray.size_append, plen, leafSize, leafLength, if_neg low]

private theorem join_from_exact {α : Type} (xs : List α) (value : α → Item) (length : α → Nat)
    (each : ∀ x ∈ xs, ∃ b, encode (value x) = .ok b ∧ b.size = length x) (acc : ByteArray) :
    ∃ out, joinEncodingsFrom (xs.map value) acc = .ok out ∧
      out.size = acc.size + (xs.map length).sum := by
  induction xs generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons x rest ih =>
    obtain ⟨b, encoded, size⟩ := each x (by simp)
    obtain ⟨out, joined, total⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy)) (acc ++ b)
    refine ⟨out, ?_, ?_⟩
    · simpa [joinEncodingsFrom, encoded, bind, Except.bind] using joined
    · simpa [ByteArray.size_append, size, Nat.add_assoc] using total

private theorem join_exact {α : Type} (xs : List α) (value : α → Item) (length : α → Nat)
    (each : ∀ x ∈ xs, ∃ b, encode (value x) = .ok b ∧ b.size = length x) :
    ∃ out, joinEncodings (xs.map value) = .ok out ∧ out.size = (xs.map length).sum := by
  cases xs with
  | nil => exact ⟨.empty, rfl, rfl⟩
  | cons x rest =>
    obtain ⟨b, encoded, size⟩ := each x (by simp)
    obtain ⟨out, joined, total⟩ := join_from_exact rest value length
      (fun y hy => each y (List.mem_cons_of_mem _ hy)) b
    exact ⟨out, by simpa [joinEncodings, encoded, bind, Except.bind] using joined,
      by simpa [size] using total⟩

/-- The measured size of every representable subtree is the byte length of
its canonical EthLib encoding, including the short single-byte case. -/
theorem encode_itemAt {rs : Array Record} {data : ByteArray} (wf : WellFormed rs data)
    (i : Nat) (inside : i < rs.size) (fits : subtreeLength rs data i < wordLimit) :
    ∃ out, encode (itemAt rs data i) = .ok out ∧ out.size = subtreeLength rs data i := by
  have recurrence := subtreeLength_eq rs data i inside
  obtain ⟨_, subtreeFit, fields⟩ := wf.record i inside
  rw [itemAt.eq_def, dif_pos inside]
  cases kind : (recordAt rs i).kind with
  | bytes =>
    simp only [kind] at fields ⊢
    simp only [recordLength, kind] at recurrence
    rw [recurrence] at fits ⊢
    exact subrange_leaf data _ _ fields.2 fits
  | list =>
    simp only [kind] at fields ⊢
    simp only [recordLength, kind] at recurrence
    let indices := childrenOf rs i
    have each : ∀ j ∈ indices, ∃ b, encode (itemAt rs data j) = .ok b ∧ b.size = subtreeLength rs data j := by
      intro j mem
      have bounds := childIndices_bounds rs _ _ j mem
      have childSize := child_subtree_le (data := data) inside kind mem
      exact encode_itemAt wf j (by omega) (Nat.lt_of_le_of_lt childSize fits)
    obtain ⟨payload, encoded, size⟩ := join_exact indices (itemAt rs data) (subtreeLength rs data) each
    have validLength : payload.size < wordLimit := by dsimp [indices] at size; omega
    obtain ⟨p, pre, plen⟩ := prefix_exact .list _ validLength
    refine ⟨p ++ payload, ?_, ?_⟩
    · simp only [List.map_subtype, List.unattach_attach, encode]
      simp [encoded, pre, indices, bind, pure, Except.bind, Except.pure] at *
    · rw [ByteArray.size_append, plen, size, recurrence]
termination_by rs.size - i
decreasing_by omega

end Rlp.Reference
