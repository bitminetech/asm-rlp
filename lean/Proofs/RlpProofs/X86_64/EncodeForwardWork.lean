import RlpProofs.X86_64.EncodeForwardRun

namespace Rlp.X86_64

open Rlp.Reference

def sourceWork (record : Record) : Nat := if record.kind = .bytes then record.length else 0

private theorem forward_cost {records : Array Record} {first count : Nat}
    (bounds : first+count = records.size) :
    forwardWork records first count =
      169*count + 8*((records.toList.drop first).map sourceWork).sum := by
  induction count generalizing first with
  | zero =>
    have done : records.toList.length ≤ first := by rw [Array.length_toList]; omega
    rw [forwardWork, List.drop_eq_nil_of_le done]
    rfl
  | succ count ih =>
    have inside : first < records.size := by omega
    have listInside : first < records.toList.length := by simpa using inside
    have row : records.toList[first] = recordAt records first := by
      rw [Array.getElem_toList, recordAt, Array.getElem?_eq_getElem inside]
      rfl
    rw [forwardWork, ih (first := first+1) (by omega), List.drop_eq_getElem_cons listInside,
      List.map_cons, List.sum_cons, row]
    unfold encodeRecordWork sourceWork
    split <;> omega

private theorem fold_source_sum (rows : List Record) (initial : Nat) :
    rows.foldl (fun n r => if r.kind = .bytes then n+r.length else n) initial =
      initial + (rows.map sourceWork).sum := by
  induction rows generalizing initial with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    unfold sourceWork
    split <;> omega

theorem forwardWork_full (records : Array Record) :
    forwardWork records 0 records.size =
      169*records.size + 8*(records.foldl (fun n r => if r.kind = .bytes then n+r.length else n) 0) := by
  rw [forward_cost (by omega), List.drop_zero, ← Array.foldl_toList, fold_source_sum, Nat.zero_add]

end Rlp.X86_64
