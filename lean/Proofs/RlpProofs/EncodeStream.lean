import RlpReference.Encode
import RlpProofs.ListHeader

namespace Rlp.Reference
open EthLib.Serialization.Rlp

/-- One iteration of the forward record loop emits an entire byte string or
just the enclosing list prefix. Its children follow in subsequent records. -/
def wirePiece (rs : Array Record) (data : ByteArray) (i : Nat) : ByteArray :=
  let row := recordAt rs i
  let result := match row.kind with
    | .bytes => encodeBytes (data.extract row.offset (row.offset+row.length))
    | .list => lengthPrefix .list ((childrenOf rs i).map (subtreeLength rs data)).sum
  result.toOption.getD ByteArray.empty

def wireSpan (piece : Nat → ByteArray) (start : Nat) : Nat → ByteArray
  | 0 => ByteArray.empty
  | n+1 => piece start ++ wireSpan piece (start+1) n

theorem wireSpan_append (piece : Nat → ByteArray) (start n m : Nat) :
    wireSpan piece start (n+m) = wireSpan piece start n ++ wireSpan piece (start+n) m := by
  induction n generalizing start with
  | zero => simp [wireSpan]
  | succ n ih =>
    rw [Nat.succ_add,wireSpan,wireSpan,ih]
    simp only [ByteArray.append_assoc,show start+1+n = start+(n+1) by omega]

theorem wireSpan_next (piece : Nat → ByteArray) (start n : Nat) :
    wireSpan piece start (n+1) = wireSpan piece start n ++ piece (start+n) := by
  rw [wireSpan_append piece start n 1]
  simp [wireSpan]

private theorem joined_from (xs : List Item) (acc : ByteArray) :
    joinEncodingsFrom xs acc = (do return acc ++ (← joinEncodingsFrom xs ByteArray.empty)) := by
  induction xs generalizing acc with
  | nil => simp [joinEncodingsFrom,bind,Except.bind,pure,Except.pure]
  | cons x xs ih =>
    cases h : encode x with
    | error err => simp [joinEncodingsFrom,h,bind,Except.bind]
    | ok b =>
      simp only [joinEncodingsFrom,h,bind,Except.bind,ByteArray.empty_append]
      rw [ih (acc++b),ih b]
      cases joinEncodingsFrom xs ByteArray.empty <;> simp [bind,pure,Except.bind,Except.pure,ByteArray.append_assoc]

private theorem joined_empty (xs : List Item) : joinEncodings xs = joinEncodingsFrom xs ByteArray.empty := by
  cases xs with
  | nil => rfl
  | cons x xs => cases h : encode x <;> simp [joinEncodings,joinEncodingsFrom,h,bind,Except.bind]

private theorem partition_span {rs : Array Record} {value : Nat → Item} {piece : Nat → ByteArray}
    {length : Nat → Nat} {start stop : Nat} (part : Partition rs start stop)
    (each : ∀ j ∈ childIndices rs start stop,
      encode (value j) = .ok (wireSpan piece j (recordAt rs j).items) ∧
        (wireSpan piece j (recordAt rs j).items).size = length j) :
    joinEncodings ((childIndices rs start stop).map value) = .ok (wireSpan piece start (stop-start)) ∧
      (wireSpan piece start (stop-start)).size = ((childIndices rs start stop).map length).sum := by
  induction part with
  | done stop => simp [childIndices,joinEncodings,wireSpan]
  | @next i stop inside positive rest ih =>
    let n := (recordAt rs i).items
    have ordered := rest.ordered
    have first : i < stop := by omega
    have indices : childIndices rs i stop = i :: childIndices rs (i+n) stop := by
      rw [childIndices,if_pos first,Nat.max_eq_right (by omega : 1 ≤ (recordAt rs i).items)]
    rw [indices] at each ⊢
    obtain ⟨head,headSize⟩ := each i List.mem_cons_self
    obtain ⟨tail,tailSize⟩ := ih (fun j h => each j (List.mem_cons_of_mem _ h))
    have span : wireSpan piece i (stop-i) = wireSpan piece i n ++ wireSpan piece (i+n) (stop-(i+n)) := by
      rw [←wireSpan_append]
      congr 1
      dsimp [n] at *
      omega
    rw [span]
    refine ⟨?_,by simp only [List.map_cons,List.sum_cons,ByteArray.size_append,n,headSize,tailSize]⟩
    rw [joined_empty] at tail
    simp only [List.map_cons,joinEncodings,head,bind,Except.bind]
    rw [joined_from,tail]
    rfl

/-- Concatenating the preorder span gives exactly the upstream tree encoding,
byte for byte. The measured subtree length is the loop cursor advance. -/
theorem encode_subtree_span {rs : Array Record} {data : ByteArray} (wf : WellFormed rs data)
    (i : Nat) (inside : i < rs.size) (fits : subtreeLength rs data i < wordLimit) :
    let bytes := wireSpan (wirePiece rs data) i (recordAt rs i).items
    encode (itemAt rs data i) = .ok bytes ∧ bytes.size = subtreeLength rs data i := by
  dsimp only
  obtain ⟨actual,encoded,measured⟩ := encode_itemAt wf i inside fits
  suffices exactBytes : encode (itemAt rs data i) = .ok (wireSpan (wirePiece rs data) i (recordAt rs i).items) by
    exact ⟨exactBytes,Except.ok.inj (encoded.symm.trans exactBytes) ▸ measured⟩
  obtain ⟨positive,bounded,fields⟩ := wf.record i inside
  rw [itemAt.eq_def,dif_pos inside]
  cases kind : (recordAt rs i).kind with
  | bytes =>
    simp only [kind] at fields
    rw [itemAt.eq_def,dif_pos inside] at encoded
    simp only [kind,encode] at encoded ⊢
    rw [fields.1]
    simp [wireSpan,wirePiece,kind,encoded,Except.toOption]
  | list =>
    simp only [kind] at fields
    have each : ∀ j ∈ childrenOf rs i,
        encode (itemAt rs data j) = .ok (wireSpan (wirePiece rs data) j (recordAt rs j).items) ∧
          (wireSpan (wirePiece rs data) j (recordAt rs j).items).size = subtreeLength rs data j := by
      intro j mem
      have bound := childIndices_bounds rs _ _ j mem
      have limit := child_subtree_le (data := data) inside kind mem
      exact encode_subtree_span wf j (by omega) (Nat.lt_of_le_of_lt limit fits)
    obtain ⟨children,size⟩ := partition_span fields each
    change joinEncodings ((childrenOf rs i).map (itemAt rs data)) = .ok _ at children
    change _ = ((childrenOf rs i).map (subtreeLength rs data)).sum at size
    have recurrence := subtreeLength_eq rs data i inside
    simp only [recordLength,kind] at recurrence
    have limit : ((childrenOf rs i).map (subtreeLength rs data)).sum < wordLimit := by omega
    obtain ⟨p,header,_⟩ := prefix_exact .list _ limit
    have count : i+(recordAt rs i).items-(i+1) = (recordAt rs i).items-1 := by omega
    rw [count] at children size
    simp only [List.map_subtype,List.unattach_attach,encode,children,bind,Except.bind,size,header,pure,Except.pure]
    rw [show (recordAt rs i).items = ((recordAt rs i).items-1)+1 by omega,wireSpan]
    simp [wirePiece,kind,header,Except.toOption,encode,children,bind,pure,Except.bind,Except.pure,size]
termination_by rs.size-i
decreasing_by omega

/-- The output cursor after a prefix cannot exceed the remaining destination
extent established at entry. -/
theorem wireSpan_prefix_size (piece : Nat → ByteArray) (start n count : Nat) (within : n ≤ count) :
    (wireSpan piece start n).size ≤ (wireSpan piece start count).size := by
  have span := wireSpan_append piece start n (count-n)
  rw [show n+(count-n) = count by omega] at span
  rw [span,ByteArray.size_append]
  omega

/-- The list emitter recovers the payload from the measured total without
reading any of the descendants again. -/
theorem wirePiece_list {rs : Array Record} {data : ByteArray} {i : Nat} (inside : i < rs.size)
    (kind : (recordAt rs i).kind = .list) (fits : subtreeLength rs data i < wordLimit) :
    let total := subtreeLength rs data i
    let payload := if total ≤ 56 then total-1 else total-1-inferLengthWidth total 1
    wirePiece rs data i = (lengthPrefix .list payload).toOption.getD ByteArray.empty := by
  let n := ((childrenOf rs i).map (subtreeLength rs data)).sum
  have size := subtreeLength_eq rs data i inside
  simp only [recordLength,kind] at size
  change subtreeLength rs data i = prefixSize n+n at size
  dsimp only
  simp only [wirePiece,kind]
  change (lengthPrefix .list n).toOption.getD _ = _
  rw [size]
  by_cases short : n < 56
  · rw [if_pos ((short_list_iff n).mpr short),prefixSize,if_pos short,show 1+n-1 = n by omega]
  · rw [if_neg (fun h => short ((short_list_iff n).mp h)),recover_list_payload (by omega) (by omega)]

/-- The caller-visible successful wire buffer is the concatenation produced
by a single forward traversal of all records. -/
theorem encode_stream {rs : Array Record} {data : ByteArray} (wf : WellFormed rs data)
    (scratch capacity : Nat) (room : scratchSize rs.size ≤ scratch)
    (fits : 24+subtreeLength rs data 0 < wordLimit) (output : 24+subtreeLength rs data 0 ≤ capacity) :
    rlp_encode rs data scratch capacity = .ok (wireSpan (wirePiece rs data) 0 rs.size) ∧
      (wireSpan (wirePiece rs data) 0 rs.size).size = subtreeLength rs data 0 := by
  obtain ⟨bytes,value,canonical,_⟩ := encode_complete wf scratch capacity room fits output
  obtain ⟨exactBytes,actualSize⟩ := encode_subtree_span wf 0 wf.nonempty (by omega)
  rw [wf.root] at exactBytes actualSize
  exact ⟨Except.ok.inj (canonical.symm.trans exactBytes) ▸ value,actualSize⟩

end Rlp.Reference
