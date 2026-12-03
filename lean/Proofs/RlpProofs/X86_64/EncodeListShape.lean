import RlpProofs.EncodeStream

namespace Rlp.X86_64

open Rlp.Reference EthLib.Base.ByteOrder EthLib.Serialization.Rlp

/-- A list's measured serialized length supplies the exact header operands. -/
theorem list_header_operands {records : Array Record} {data : ByteArray} {i : Nat}
    (inside : i < records.size) (kind : (recordAt records i).kind = .list)
    (fits : subtreeLength records data i < wordLimit) :
    let total := subtreeLength records data i
    let payload := if total ≤ 56 then total - 1 else total - 1 - inferLengthWidth total 1
    total > 0 ∧ payload < wordLimit ∧
    (total ≤ 56 ↔ payload < 56) ∧
    (56 < total → inferLengthWidth total 1 = byteLength payload) ∧
    wirePiece records data i = (lengthPrefix .list payload).toOption.getD ByteArray.empty := by
  let n := ((childrenOf records i).map (subtreeLength records data)).sum
  have size := subtreeLength_eq records data i inside
  simp only [recordLength, kind] at size
  change subtreeLength records data i = prefixSize n + n at size
  have fitsPayload : n < wordLimit := by omega
  have positive : 0 < prefixSize n := by unfold prefixSize; split <;> omega
  have short := short_list_iff n
  have value : (if subtreeLength records data i ≤ 56 then subtreeLength records data i - 1
      else subtreeLength records data i - 1 - inferLengthWidth (subtreeLength records data i) 1) = n := by
    rw [size]
    split
    · have small := short.mp (by assumption)
      rw [prefixSize, if_pos small]
      omega
    · exact recover_list_payload (by omega : 56 ≤ n) fitsPayload
  refine ⟨by omega, ?_, ?_, ?_, wirePiece_list inside kind fits⟩
  · simpa only [value] using fitsPayload
  · rw [value, size]
    exact short
  · intro long
    rw [value, size]
    have large : 56 ≤ n := by omega
    exact inferLengthWidth_correct large fitsPayload (byteLength_pos (by omega))

end Rlp.X86_64
