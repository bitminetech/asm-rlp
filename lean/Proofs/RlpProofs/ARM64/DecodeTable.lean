import RlpProofs.ARM64.DecodeRecordMemory
import RlpProofs.RecordTable

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference

abbrev StoredRecords (m : Arm64.Memory) (base : Addr) (rs : Array Record) :=
  RecordsAt m.read8 base rs

theorem StoredRecords.append {m : Arm64.Memory} {base : Addr} {rs : Array Record}
    (before : StoredRecords m base rs) (r : Record) (room : slotOffset (rs.size+1) ≤ 2^64)
    (start : r.offset < 2^64) (length : r.length < 2^64) (count : r.items < 2^64) :
    StoredRecords (storeRecord m base (slotOffset rs.size) r) base (rs.push r) := by
  apply RecordsAt.append
  · intro i old
    exact storeRecord_keep _ _ r (by unfold slotOffset at *; omega)
      (by unfold slotOffset; omega) (before i old)
  · exact storeRecord_at _ _ _ _ (by unfold slotOffset at *; omega) start length count

/-- Closing a frame replaces only its fourth word. All other fields, including
other open lists' parent indices, retain their previously proved layouts. -/
theorem StoredRecords.close {m : Arm64.Memory} {base : Addr} {rs : Array Record}
    (before : StoredRecords m base rs) (i : Nat) (inside : i < rs.size)
    (room : slotOffset rs.size ≤ 2^64) :
    StoredRecords (putWord m base (slotOffset i+24) (rs.size-i)) base
      (rs.modify i fun r => {r with items := rs.size-i}) := by
  intro j hj
  have old : j < rs.size := by simpa using hj
  have atRow := before j old
  have within : slotOffset i+24+8 ≤ 2^64 := by unfold slotOffset at *; omega
  have field (pos v : Nat) (fits : pos+8 ≤ 2^64) (apart : pos+8 ≤ slotOffset i+24 ∨ slotOffset i+24+8 ≤ pos)
      (h : WordAt m.read8 base pos v) :
      WordAt (putWord m base (slotOffset i+24) (rs.size-i)).read8 base pos v :=
    keepWord m base h fits within apart
  rw [Array.getElem_modify]
  split
  next equal =>
    subst j
    refine ⟨field _ _ (by omega) (by omega) atRow.1,
      field _ _ (by omega) (by omega) atRow.2.1, field _ _ (by omega) (by omega) atRow.2.2.1,?_⟩
    exact putWord_at _ _ _ _ (by unfold slotOffset at room; omega)
  next different =>
    refine ⟨field _ _ ?_ ?_ atRow.1,field _ _ ?_ ?_ atRow.2.1,
      field _ _ ?_ ?_ atRow.2.2.1,field _ _ ?_ ?_ atRow.2.2.2⟩ <;> unfold slotOffset at * <;> omega

end Rlp.ARM64
