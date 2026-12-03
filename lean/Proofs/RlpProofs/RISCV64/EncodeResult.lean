import RlpProofs.EncodeStream
import RlpProofs.RISCV64.EncodeAdmission

namespace Rlp.RISCV64

open Rlp.Reference

/-- The linked encoder checks the measurement status before the separate
unsigned output header and capacity tests. -/
theorem encode_result_from_admission {rs : Array Record} {bytes : ByteArray}
    (wellFormed : WellFormed rs bytes) (scratch capacity : Nat) :
    rlp_encode rs bytes scratch capacity =
      match rlp_measure rs bytes scratch with
      | .error err => .error err
      | .ok _ =>
        match encodeCapacityError (subtreeLength rs bytes 0) capacity with
        | some err => .error err
        | none => .ok (wireSpan (wirePiece rs bytes) 0 rs.size) := by
  by_cases short : scratch < scratchSize rs.size
  · rw [measure_short rs bytes scratch short]
    simp [rlp_encode, rlp_encode_size, measure_short rs bytes scratch short, bind, Except.bind]
  have space := Nat.le_of_not_gt short
  have measure := measure_sufficient rs bytes scratch space
  have size := encode_size_exact rs bytes scratch space
  change rlp_measure rs bytes scratch =
    (if subtreeLength rs bytes 0 ≥ wordLimit then .error .lengthOverflow else .ok (lengths rs bytes))
    at measure
  change rlp_encode_size rs bytes scratch =
    (if 24 + subtreeLength rs bytes 0 ≥ wordLimit then .error .lengthOverflow
     else .ok (24 + subtreeLength rs bytes 0)) at size
  rw [measure]
  by_cases unrepresentable : subtreeLength rs bytes 0 ≥ wordLimit
  · rw [if_pos unrepresentable]
    have no : 24 + subtreeLength rs bytes 0 ≥ wordLimit := by omega
    simp [rlp_encode, size, no, bind, Except.bind]
  rw [if_neg unrepresentable]
  by_cases overflow : wordLimit ≤ subtreeLength rs bytes 0 + 24
  · have no : 24 + subtreeLength rs bytes 0 ≥ wordLimit := by omega
    simp [rlp_encode, size, no, encodeCapacityError, overflow, bind, Except.bind]
  have rootFits : 24 + subtreeLength rs bytes 0 < wordLimit := by omega
  by_cases missing : capacity < 24 + subtreeLength rs bytes 0
  · simp [rlp_encode, size, Nat.not_le_of_gt rootFits, encodeCapacityError, overflow, missing,
      bind, Except.bind, throw, Except.throw, MonadExceptOf.throw]
  · simpa only [encodeCapacityError, if_neg overflow, if_neg missing] using
      (encode_stream wellFormed scratch capacity space rootFits (Nat.le_of_not_gt missing)).1

#print axioms encode_result_from_admission

end Rlp.RISCV64
