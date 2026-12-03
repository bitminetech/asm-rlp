import RlpReference.Tree

namespace Rlp.Reference

/-- The input contract requires one complete tree rooted at record zero. -/
def item (records : Array Record) (data : ByteArray) : Option EthLib.Serialization.Rlp.Item :=
  if records.size = 0 then none else some (itemAt records data 0)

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

/-- Sufficient scratch and output capacity produce exactly the upstream
encoding of the represented tree, with the length reported by measurement. -/
theorem encode_complete {records : Array Record} {data : ByteArray} (wf : WellFormed records data)
    (scratch capacity : Nat) (enoughScratch : scratchSize records.size ≤ scratch)
    (sizeFits : 24 + subtreeLength records data 0 < wordLimit)
    (enoughOutput : 24 + subtreeLength records data 0 ≤ capacity) :
    ∃ bytes, rlp_encode records data scratch capacity = .ok bytes ∧
      EthLib.Serialization.Rlp.encode (itemAt records data 0) = .ok bytes ∧
      bytes.size = subtreeLength records data 0 := by
  obtain ⟨bytes, encoded, size⟩ := encode_itemAt wf 0 wf.nonempty (by omega)
  have needed := encode_size_exact records data scratch enoughScratch
  change rlp_encode_size records data scratch = (if 24 + subtreeLength records data 0 ≥ wordLimit
    then .error .lengthOverflow else .ok (24 + subtreeLength records data 0)) at needed
  rw [if_neg (by omega)] at needed
  refine ⟨bytes, ?_, encoded, size⟩
  have root : item records data = some (itemAt records data 0) :=
    if_neg (Nat.ne_of_gt wf.nonempty)
  simp [rlp_encode, needed, root, encoded, show ¬capacity < 24 + subtreeLength records data 0 by omega,
    bind, Except.bind, pure, Except.pure, Except.mapError]

end Rlp.Reference
