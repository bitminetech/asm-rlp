import RlpProofs.RISCV64.EncodeReadHistory

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

theorem encoder_write_in_history {events : List Event} {prior : List Addr} {event : Event} {a : Addr}
    (observed : event ∈ events) (wrote : a ∈ event.writes) :
    a ∈ events.foldl (fun waiting current => current.writes ++ waiting) prior := by
  induction events generalizing prior with
  | nil => cases observed
  | cons head rest ih =>
    rcases List.mem_cons.mp observed with rfl | later
    · have monotone : ∀ (history : List Event) (earlier : List Addr),
          earlier ⊆ history.foldl (fun waiting current => current.writes ++ waiting) earlier := by
        intro history
        induction history with
        | nil => intro earlier a seen; exact seen
        | cons next tail loop =>
          intro earlier a seen
          exact loop (next.writes ++ earlier) (List.mem_append_right _ seen)
      exact monotone rest (event.writes ++ prior) (List.mem_append_left _ wrote)
    · exact ih later

/-- Every scratch byte consulted by the encoder after a successful
measurement already appears in a real store observation. -/
theorem EncodeMeasured.scratch_history {p : Placement} {s : CPU} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (measured : EncodeMeasured p s items data scratch out io bo rs bytes)
    (wf : WellFormed rs bytes) {lengths : Array Nat}
    (success : rlp_measure rs bytes scratch.bytes = .ok lengths)
    {a : Addr} (word : writtenSlotRange scratch.base 0 rs.size a) (prior : List Addr) :
    a ∈ (measured.rows.map fun row => observation row.2 row.1).foldl
      (fun w event => event.writes ++ w) prior := by
  obtain ⟨i,_,inside,lane,within,rfl⟩ := word
  have site := encode_measure_writes_length items data scratch io bo wf success i inside
  have here : (writeSite 0xbc (cellAt scratch.base i)).atBase (Routine.measure.address p.code.base) ∈
      blockObservations measured.rows := by
    rw [measured.observed]
    exact List.mem_map.mpr ⟨_,site,rfl⟩
  obtain ⟨row,seen,image⟩ := List.mem_map.mp here
  apply encoder_write_in_history (event := observation row.2 row.1)
  · exact List.mem_map.mpr ⟨row,seen,rfl⟩
  · have sameWrites : (observation row.2 row.1).writes = addressSpan (cellAt scratch.base i) 8 :=
      congrArg Event.writes image
    rw [sameWrites]
    apply List.mem_map.mpr
    refine ⟨lane,List.mem_range.mpr within,?_⟩
    · rw [cellAt,BitVec.add_assoc,← BitVec.ofNat_add]

#print axioms EncodeMeasured.scratch_history

end Rlp.RISCV64
