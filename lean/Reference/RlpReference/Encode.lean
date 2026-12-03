import RlpReference.Measure

namespace Rlp.Reference

structure Subtree (α : Type) where
  count : Nat
  value : α

/-- Split off the direct children represented by the next `count` records. -/
def children {α} (count : Nat) (forest : List (Subtree α)) (acc : List α) :
    Option (List α × List (Subtree α)) :=
  if count = 0 then some (acc.reverse, forest)
  else match forest with
  | [] => none
  | t :: rest =>
    if t.count ≤ count then children (count - t.count) rest (t.value :: acc)
    else none
termination_by forest.length

/-- Interpret the pre-order ABI records bottom-up. List offsets and lengths are
unused, and separate byte records can refer to overlapping input ranges. -/
def foldRecords {α} (records : Array Record) (data : ByteArray)
    (leaf : Nat → Nat → α) (branch : List α → α) : Option (α × List α) := do
  let mut forest : List (Subtree α) := []
  let mut values := []
  for record in records.reverse do
    if record.items = 0 then failure
    let (value, rest) ← match record.kind with
      | .bytes =>
        if record.items = 1 && record.offset + record.length ≤ data.size then
          some (leaf record.offset record.length, forest)
        else none
      | .list => do
        let (contents, rest) ← children (record.items - 1) forest []
        pure (branch contents, rest)
    forest := ⟨record.items, value⟩ :: rest
    values := value :: values
  match forest with
  | [root] => return (root.value, values)
  | _ => failure

def item (records : Array Record) (data : ByteArray) : Option EthLib.Serialization.Rlp.Item :=
  (foldRecords records data
    (fun off len => .bytes (data.extract off (off+len))) .list).map Prod.fst

def rlp_measure (records : Array Record) (data : ByteArray) (scratch : Nat) :
    Result (Array Nat) := do
  if scratch < scratchSize records.size then throw .bufferTooSmall
  let measured := lengths records data
  if measured[0]?.getD 0 ≥ wordLimit then throw .lengthOverflow
  return measured

def rlp_encode_size (records : Array Record) (data : ByteArray) (scratch : Nat) : Result Nat := do
  let measured ← rlp_measure records data scratch
  let size := 24 + measured[0]?.getD 0
  if size ≥ wordLimit then throw .lengthOverflow
  return size

def rlp_encode (records : Array Record) (data : ByteArray) (scratch capacity : Nat) :
    Result ByteArray := do
  let size ← rlp_encode_size records data scratch
  if capacity < size then throw .bufferTooSmall
  let some root := item records data | throw .nonCanonical
  (EthLib.Serialization.Rlp.encode root).mapError (fun _ => .lengthOverflow)

theorem measure_short (records : Array Record) (data : ByteArray) (scratch : Nat)
    (h : scratch < scratchSize records.size) :
    rlp_measure records data scratch = .error .bufferTooSmall := by
  simp [rlp_measure, h, bind, Except.bind]

theorem measure_sufficient (records : Array Record) (data : ByteArray) (scratch : Nat)
    (h : scratchSize records.size ≤ scratch) :
    rlp_measure records data scratch =
      if (lengths records data)[0]?.getD 0 ≥ wordLimit then .error .lengthOverflow
      else .ok (lengths records data) := by
  simp [rlp_measure, show ¬scratch < scratchSize records.size by omega,
    bind, Except.bind, pure, Except.pure]

theorem encode_size_exact (records : Array Record) (data : ByteArray) (scratch : Nat)
    (enough : scratchSize records.size ≤ scratch) :
    rlp_encode_size records data scratch =
      let size := 24 + (lengths records data)[0]?.getD 0
      if size ≥ wordLimit then .error .lengthOverflow else .ok size := by
  simp only [rlp_encode_size, measure_sufficient records data scratch enough]
  split
  next h =>
    simp [show 24 + (lengths records data)[0]?.getD 0 ≥ wordLimit by omega, bind, Except.bind]
  next =>
    simp only [bind, Except.bind]
    split <;> rfl

/-- The contents of every successful output are the pinned upstream encoding. -/
theorem rlp_encode_canonical {records data scratch capacity root bytes}
    (represents : item records data = some root)
    (success : rlp_encode records data scratch capacity = .ok bytes) :
    EthLib.Serialization.Rlp.encode root = .ok bytes := by
  unfold rlp_encode at success
  cases hs : rlp_encode_size records data scratch <;> simp [hs, bind, Except.bind] at success
  next val =>
    split at success
    · contradiction
    · simp [represents] at success
      cases hv : EthLib.Serialization.Rlp.encode root <;> simp [hv, Except.mapError, pure, Except.pure] at success
      exact congrArg Except.ok success

end Rlp.Reference
