import RlpProofs.X86_64.EncodeCopyBytes

namespace Rlp.X86_64

open X86 Rlp.Reference

def copiedRange (base : Val) (length : Nat) (a : Val) : Prop :=
  ∃ offset < length, a = base + BitVec.ofNat 64 offset

/-- The native copy has written exactly the processed output lanes. Source
bytes are supplied by the measured entry state, so unchanged bytes remain
available at each advancing load. -/
structure CopyPrefix (source dest : Val) (initial current : Mem) (count : Nat) : Prop where
  copied : ∀ index < count,
    current.read (dest + BitVec.ofNat 64 index) = initial.read (source + BitVec.ofNat 64 index)
  frame : ∀ a, ¬ copiedRange dest count a → current.read a = initial.read a

theorem CopyPrefix.start (source dest : Val) (mem : Mem) : CopyPrefix source dest mem mem 0 :=
  ⟨fun _ impossible => False.elim (Nat.not_lt_zero _ impossible), fun _ _ => rfl⟩

private theorem distinct_offsets (base : Val) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) :
    base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j → i = j := by
  intro addresses
  have same := (BitVec.add_right_inj base).mp addresses
  have numeric := congrArg BitVec.toNat same
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using numeric

/-- Abstract one ordered extension of the copied prefix by a native write
whose exact stored bytes and memory frame have already been checked. -/
theorem CopyPrefix.extend
    {source dest : Val} {initial current next : Mem} {count chunk : Nat}
    (before : CopyPrefix source dest initial current count)
    (fits : count + chunk < 2 ^ 64)
    (separate : ∀ i < count + chunk, ∀ j < count + chunk,
      source + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j)
    (word : ∀ j < chunk, next.read ((dest + BitVec.ofNat 64 count) + BitVec.ofNat 64 j) =
      current.read ((source + BitVec.ofNat 64 count) + BitVec.ofNat 64 j))
    (frame : ∀ a, (∀ k < chunk, dest + BitVec.ofNat 64 count + BitVec.ofNat 64 k ≠ a) →
      next.read a = current.read a) :
    CopyPrefix source dest initial next (count + chunk) := by
  constructor
  · intro i limit
    by_cases handled : i < count
    · rw [frame _ (by
        intro k bounded same
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
        have eq := distinct_offsets dest (by omega) (by omega) same
        omega)]
      exact before.copied i handled
    · let lane := i - count
      have laneBound : lane < chunk := by omega
      have index : count + lane = i := by omega
      have value := word lane laneBound
      rw [BitVec.add_assoc dest, BitVec.add_assoc source, ← BitVec.ofNat_add, index] at value
      rw [value]
      apply before.frame
      rintro ⟨j, old, same⟩
      exact separate i limit j (by omega) same
  · intro addr outside
    calc
      next.read addr = current.read addr := frame _ (by
        intro k small equality
        apply outside
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equality
        exact ⟨count + k, by omega, equality.symm⟩)
      _ = initial.read addr := before.frame _ (fun ⟨i, h, eq⟩ => outside ⟨i, by omega, eq⟩)

theorem copy_prefix_word
    {source dest : Val} {initial state : Mem} {count : Nat}
    (before : CopyPrefix source dest initial state count) (fits : count + 8 < 2^64)
    (separate : ∀ i < count + 8, ∀ j < count + 8, source + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    CopyPrefix source dest initial
      (state.writeSize .q (dest + BitVec.ofNat 64 count) (state.readSize .q (source + BitVec.ofNat 64 count)))
      (count + 8) := by
  apply before.extend fits separate
  · exact fun _ => copy_word_lane state (source + BitVec.ofNat 64 count) (dest + BitVec.ofNat 64 count)
  · exact fun addr apart => writeN_frame _ _ addr _ 8 apart

theorem copy_prefix_byte
    {source dest : Val} {initial state : Mem} {count : Nat}
    (before : CopyPrefix source dest initial state count) (fits : count + 1 < 2^64)
    (separate : ∀ i < count + 1, ∀ j < count + 1, source + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j) :
    CopyPrefix source dest initial
      (state.write (dest + BitVec.ofNat 64 count) (state.read (source + BitVec.ofNat 64 count)))
      (count + 1) := by
  apply before.extend fits separate
  · intro j tiny
    have zero : j = 0 := by omega
    subst j
    simp [BitVec.add_zero, Mem.read_write_same]
  · intro addr apart
    apply Mem.read_write_ne
    intro eq
    exact apart 0 (by omega) (by simpa using eq.symm)

end Rlp.X86_64
