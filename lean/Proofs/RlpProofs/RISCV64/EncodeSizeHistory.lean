import RlpProofs.RISCV64.EncodeSizeEvents
import RlpProofs.RISCV64.EncodeSizeWrittenRoot
import RlpProofs.RISCV64.NestedSafety
import RlpProofs.RISCV64.EncodeSizeContinuation

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Baseline (Event Placement)
open Rlp.Layout Rlp.Reference

private def written (events : List Event) (initial : List Addr) : List Addr :=
  events.foldl (fun prev event => event.writes ++ prev) initial

private theorem old_byte {events : List Event} {initial : List Addr} {a : Addr}
    (h : a ∈ initial) : a ∈ written events initial := written_history_member.mpr (Or.inl h)

private theorem new_byte {events : List Event} {initial : List Addr} {a : Addr} {e : Event}
    (found : e ∈ events) (atWrite : a ∈ e.writes) : a ∈ written events initial :=
  written_history_member.mpr (Or.inr ⟨e, found, atWrite⟩)

private theorem project_mem {events : List Event} {model : List MeasureEventSite} {base : Addr}
    (relation : events.map stripEvent = model.map (MeasureEventSite.atBase base))
    {e : Event} (member : e ∈ events) :
    ∃ site ∈ model, stripEvent e = site.atBase base := by
  have this : stripEvent e ∈ events.map stripEvent := List.mem_map.mpr ⟨e, member, rfl⟩
  rw [relation] at this
  obtain ⟨site, member, same⟩ := List.mem_map.mp this
  exact ⟨site, member, same.symm⟩

private theorem projected_write {events : List Event} {model : List MeasureEventSite} {base : Addr}
    (relation : events.map stripEvent = model.map (MeasureEventSite.atBase base))
    {site : MeasureEventSite} (seen : site ∈ model) {a : Addr}
    (writes : a ∈ (site.atBase base).writes) {initial : List Addr} :
    a ∈ written events initial := by
  have member : site.atBase base ∈ model.map (MeasureEventSite.atBase base) := List.mem_map.mpr ⟨site, seen, rfl⟩
  rw [← relation] at member
  obtain ⟨event, atEvent, same⟩ := List.mem_map.mp member
  apply new_byte atEvent
  change a ∈ (stripEvent event).writes
  rwa [same]

theorem encode_size_read_history {items input scratch out : Region} {io bo : Nat}
    {rs : Array Record} {data : ByteArray} {p : Placement} {first nested middle ending : List Event}
    {ret : Event} (wf : WellFormed rs data)
    (start : first.map stripEvent = (encodeSizeStartEvents p.stack.base).map
      (MeasureEventSite.atBase (Routine.encodeSize.address p.code.base)))
    (inner : nested.map stripEvent = (measureCallEvents items input scratch io bo rs data).map
      (MeasureEventSite.atBase (Routine.measure.address p.code.base)))
    (tail : middle.map stripEvent = (encodeSizeFinishEvents rs data scratch out).map
      (MeasureEventSite.atBase (Routine.encodeSize.address p.code.base)))
    (restore : (ending ++ [ret]).map stripEvent = (encodeSizeRestoreEvents p.stack.base).map
      (MeasureEventSite.atBase (Routine.encodeSize.address p.code.base)))
    (history : ReadsAfterWrites (.measure items input scratch io bo rs data) p [] nested) :
    ReadsAfterWrites (.encodeSize items input scratch out io bo rs data) p []
      (first ++ (nested ++ (middle ++ (ending ++ [ret])))) := by
  let call := Call.encodeSize items input scratch out io bo rs data
  have firstHistory : ReadsAfterWrites call p [] first := by
    apply ReadsAfterWrites.of_existing
    intro e observed a read
    obtain ⟨site, member, same⟩ := project_mem start observed
    change a ∈ (stripEvent e).reads at read
    rw [same] at read
    simp [encodeSizeStartEvents, bareSites] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [MeasureEventSite.atBase, writeSite] at read
  have nestedHistory : ReadsAfterWrites call p (written first []) nested :=
    measure_history_to_size (by intro a nope; exact (List.not_mem_nil nope).elim) history
  have middleHistory : ReadsAfterWrites call p (written nested (written first [])) middle := by
    apply ReadsAfterWrites.of_existing
    intro e observed byte read
    obtain ⟨site, member, same⟩ := project_mem tail observed
    change byte ∈ (stripEvent e).reads at read
    rw [same] at read
    have root : ∃ measured, rlp_measure rs data scratch.bytes = .ok measured ∧
        byte ∈ addressSpan (scratch.base + 8#64) 8 := by
      cases h : rlp_measure rs data scratch.bytes with
      | error failure =>
        simp [encodeSizeFinishEvents, h, bareSites] at member
        subst site
        simp [MeasureEventSite.atBase] at read
      | ok measured =>
        cases k : rlp_encode_size rs data scratch.bytes with
        | error failure =>
          simp [encodeSizeFinishEvents, h, k, bareSites] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals
            first
            | exact ⟨measured, rfl, read⟩
            | simp [MeasureEventSite.atBase, writeSite] at read
        | ok size =>
          simp [encodeSizeFinishEvents, h, k, bareSites] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals
            first
            | exact ⟨measured, rfl, read⟩
            | simp [MeasureEventSite.atBase, writeSite] at read
    obtain ⟨measured, success, span⟩ := root
    exact Or.inr (Or.inr (Or.inr (projected_write inner
      (measure_call_writes_root items input scratch io bo wf success)
      (by simpa [MeasureEventSite.atBase, writeSite] using span))))
  have restoreHistory : ReadsAfterWrites call p (written middle (written nested (written first []))) (ending ++ [ret]) := by
    apply ReadsAfterWrites.of_existing
    intro e observed byte read
    obtain ⟨site, member, same⟩ := project_mem restore observed
    change byte ∈ (stripEvent e).reads at read
    rw [same] at read
    have old : byte ∈ written first [] := by
      simp [encodeSizeRestoreEvents, bareSites] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact projected_write start (show writeSite 2 p.stack.base ∈ _ by simp [encodeSizeStartEvents])
          (by simpa [MeasureEventSite.atBase, writeSite, readSite] using read)
      · exact projected_write start (show writeSite 4 (p.stack.base + 8#64) ∈ _ by simp [encodeSizeStartEvents])
          (by simpa [MeasureEventSite.atBase, writeSite, readSite] using read)
      · exact projected_write start (show writeSite 6 (p.stack.base + 16#64) ∈ _ by simp [encodeSizeStartEvents])
          (by simpa [MeasureEventSite.atBase, writeSite, readSite] using read)
      · simp [MeasureEventSite.atBase] at read
      · simp [MeasureEventSite.atBase] at read
    exact Or.inr (Or.inr (Or.inr (old_byte (old_byte old))))
  exact firstHistory.append (nestedHistory.append (middleHistory.append restoreHistory))

#print axioms encode_size_read_history

end Rlp.RISCV64
