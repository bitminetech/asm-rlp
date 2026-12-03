import RlpProofs.X86_64.EncodePieceTraceRanges
import RlpProofs.X86_64.MeasureWrites

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem map_range_in_region {r : Region} {offset n : Nat} (valid : r.Valid)
    (limit : offset+n ≤ r.bytes) {a : Val}
    (range : copiedRange (r.base + BitVec.ofNat 64 offset) n a) : r.Contains a := by
  obtain ⟨i, hi, rfl⟩ := range
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code_address valid (by omega)

private theorem table_scope {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray} {m : Memory}
    (valid : (Call.encode items data scratch output iOff dOff records bytes).valid m)
    {i : Nat} (inside : i < 32*records.size) :
    (Call.encode items data scratch output iOff dOff records bytes).inputReadable
      (items.base + BitVec.ofNat 64 iOff + BitVec.ofNat 64 i) := by
  have table := valid.1.1.1
  have room := table.2.2.2.1
  have sub := (subregion table.1.1 room (by omega)).1
  exact .inl (.inr (code_address sub inside))

private theorem data_scope {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray} {m : Memory}
    (valid : (Call.encode items data scratch output iOff dOff records bytes).valid m)
    {i : Nat} (inside : i < bytes.size) :
    (Call.encode items data scratch output iOff dOff records bytes).inputReadable
      (data.base + BitVec.ofNat 64 dOff + BitVec.ofNat 64 i) := by
  have source := valid.1.2.1.1
  have room := source.2.2.2.1
  have sub := (subregion source.1.1 room (by omega)).1
  exact .inr (.inr (code_address sub (by simpa using inside)))

private theorem record_trace_ranges {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray} {m : Memory} (code : Region)
    (valid : (Call.encode items data scratch output iOff dOff records bytes).valid m)
    {i : Nat} (inside : i < records.size) (fit : subtreeLength records bytes 0 < wordLimit)
    (room : 24 + encodedLength records bytes records.size ≤ output.bytes) :
    let c := Call.encode items data scratch output iOff dOff records bytes
    TraceRanges (fun a => c.inputReadable a ∨ writtenSlotRange scratch.base 0 records.size a)
      output.Contains
      (encodeRecordShape code.base (items.base+BitVec.ofNat 64 iOff) (data.base+BitVec.ofNat 64 dOff)
        (scratch.base+8) (output.base+BitVec.ofNat 64 (24+encodedLength records bytes i)) records bytes i) := by
  let c := Call.encode items data scratch output iOff dOff records bytes
  let table := items.base + BitVec.ofNat 64 iOff
  let source := data.base + BitVec.ofNat 64 dOff
  let row := table + BitVec.ofNat 64 (32*i)
  let dest := output.base + BitVec.ofNat 64 (24+encodedLength records bytes i)
  have nextSize := encodedLength_next records bytes i
  have more := encodedLength_le (records := records) (data := bytes) (show i+1 ≤ records.size by omega)
  have root := valid.1.2.2.1
  have fitRow : subtreeLength records bytes i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root root i inside) fit
  have out (a : Val) (whereByte : copiedRange dest (wirePiece records bytes i).size a) : output.Contains a :=
    map_range_in_region valid.2.1 (by omega) whereByte
  have rowAt {n : Nat} (bound : n < 32) :
      c.inputReadable (row + BitVec.ofNat 64 n) := by
    dsimp [row, table]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact table_scope valid (by omega)
  unfold encodeRecordShape
  apply TraceRanges.append
  · constructor
    · intro a h
      have read : a ∈ (Access.mk .read row 8).addresses := by
        simpa [recordSelectShape, traceReads, traceMark, Event.public, row, table] using h
      obtain ⟨lane, small, rfl⟩ := lanes_of_addresses read
      exact .inl (rowAt (by omega))
    · simp [recordSelectShape, traceWrites, traceMark, Event.public]
  · cases kind : (recordAt records i).kind with
    | list =>
      rw [if_neg (by decide : Kind.list ≠ .bytes)]
      apply (list_piece_ranges code.base _ dest inside kind fitRow).weaken _ out
      intro a ⟨j, hj, eq⟩
      apply Or.inr
      refine ⟨i, Nat.zero_le _, inside, j, hj, ?_⟩
      simpa only [BitVec.add_assoc, Nat.add_assoc, ← BitVec.ofNat_add,
        show (8 : Val) = BitVec.ofNat 64 8 from rfl] using eq
    | bytes =>
      rw [if_pos rfl]
      let r := recordAt records i
      let payload := bytes.extract r.offset (r.offset+r.length)
      have rowWF := root.record i inside
      dsimp only at rowWF
      simp only [kind] at rowWF
      have dataBound : r.offset+r.length ≤ bytes.size := rowWF.2.2.2
      have size := leaf_slice_size dataBound
      have fitB : payload.size < wordLimit := by
        change payload.size = r.length at size
        rw [size]
        have field : r.length < wordLimit := by
          have eq : records[i] = r := by
            unfold r recordAt
            rw [Array.getElem?_eq_getElem inside]
            rfl
          have field := (valid.1.1.2 ⟨i,inside⟩).2.2.1.1
          simpa only [eq] using field
        exact field
      have wire : wirePiece records bytes i = (EthLib.Serialization.Rlp.encodeBytes payload).toOption.getD ByteArray.empty := by
        simp only [wirePiece, kind, r, payload]
      unfold encodeLeafPieceShape
      apply TraceRanges.append
      · constructor
        · intro a h
          have read : a ∈ (Access.mk .read (row+16) 8).addresses ∨ a ∈ (Access.mk .read (row+8) 8).addresses := by
            simpa [leafInputShape, traceReads, traceMark, Event.public, row, table] using h
          rcases read with read | read
          · obtain ⟨j, hj, rfl⟩ := lanes_of_addresses read
            change c.inputReadable (row+BitVec.ofNat 64 16+BitVec.ofNat 64 j) ∨ _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact .inl (rowAt (by omega))
          · obtain ⟨j, hj, rfl⟩ := lanes_of_addresses read
            change c.inputReadable (row+BitVec.ofNat 64 8+BitVec.ofNat 64 j) ∨ _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact .inl (rowAt (by omega))
        · simp [leafInputShape, traceWrites, traceMark, Event.public]
      · have scope := leaf_body_ranges code.base (source+BitVec.ofNat 64 r.offset) dest (payload := payload) fitB
        change payload.size = r.length at size
        rw [size, ← wire] at scope
        apply scope.weaken _ out
        intro a range
        obtain ⟨j, hj, eq⟩ := range
        rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
        change c.inputReadable (data.base + BitVec.ofNat 64 dOff + BitVec.ofNat 64 (r.offset+j)) ∨ _
        exact .inl (data_scope valid (by omega : r.offset+j < bytes.size))

theorem forward_trace_ranges {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray} {m : Memory} (code : Region)
    (valid : (Call.encode items data scratch output iOff dOff records bytes).valid m)
    {i n : Nat} (inside : i+n ≤ records.size) (fit : subtreeLength records bytes 0 < wordLimit)
    (room : 24 + encodedLength records bytes records.size ≤ output.bytes) :
    let c := Call.encode items data scratch output iOff dOff records bytes
    TraceRanges (fun a => c.inputReadable a ∨ writtenSlotRange scratch.base 0 records.size a) output.Contains
      (forwardShape code output (items.base+BitVec.ofNat 64 iOff) (data.base+BitVec.ofNat 64 dOff)
        (scratch.base+8) records bytes i n) := by
  induction n generalizing i with
  | zero => apply TraceRanges.of_eq <;> rfl
  | succ n ih =>
    rw [forwardShape]
    apply TraceRanges.append _ (ih (by omega))
    unfold forwardStepShape
    apply TraceRanges.append
    · apply TraceRanges.append (TraceRanges.of_eq rfl rfl)
      exact record_trace_ranges code valid (by omega) fit room
    · exact TraceRanges.of_eq rfl rfl

end Rlp.X86_64
