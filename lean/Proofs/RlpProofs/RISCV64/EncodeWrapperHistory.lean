import RlpProofs.RISCV64.EncodeWrapperEvents
import RlpProofs.RISCV64.NestedSafety
import RlpProofs.RISCV64.MeasureStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Rlp.Baseline (Event Placement StackAccess)
open Rlp.Layout (Call)

private theorem restore_reads_saved {stack byte : Addr} {restore : MeasureEventSite}
    (atRestore : restore ∈ encodeRestoreEvents stack) (read : byte ∈ restore.reads) :
    ∃ save ∈ encodeStartEvents stack, byte ∈ save.writes := by
  simp [encodeRestoreEvents, bareSites] at atRestore
  rcases atRestore with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨writeSite 2 stack, by simp [encodeStartEvents], read⟩
  · exact ⟨writeSite 4 (stack + 8#64), by simp [encodeStartEvents], read⟩
  · exact ⟨writeSite 6 (stack + 16#64), by simp [encodeStartEvents], read⟩
  · exact ⟨writeSite 8 (stack + 24#64), by simp [encodeStartEvents], read⟩
  · exact ⟨writeSite 10 (stack + 32#64), by simp [encodeStartEvents], read⟩
  · cases read
  · cases read

/-- Compose the inner measure and emit histories with the five saves and
their matching restores in the linked encoder's 48-byte frame. -/
theorem encode_wrapper_read_history {p : Placement} {c : Call} {base : Addr}
    {first nested body restore : List Event}
    (start : first.map stripEvent = (encodeStartEvents p.stack.base).map (MeasureEventSite.atBase base))
    (finish : restore.map stripEvent = (encodeRestoreEvents p.stack.base).map (MeasureEventSite.atBase base))
    (measureHistory : ∀ prior, ReadsAfterWrites c p prior nested)
    (bodyHistory : ReadsAfterWrites c p
      (nested.foldl (fun prior e => e.writes ++ prior)
        (first.foldl (fun prior e => e.writes ++ prior) [])) body) :
    ReadsAfterWrites c p [] (first ++ (nested ++ (body ++ restore))) := by
  apply ReadsAfterWrites.append _ ((measureHistory _).append (bodyHistory.append _))
  · apply ReadsAfterWrites.of_existing
    intro e occurs a read
    have present : stripEvent e ∈ first.map stripEvent := List.mem_map.mpr ⟨e, occurs, rfl⟩
    rw [start] at present
    obtain ⟨site, listed, image⟩ := List.mem_map.mp present
    have same : site.reads = e.reads := congrArg Event.reads image
    rw [← same] at read
    simp [encodeStartEvents, bareSites] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases read
  · apply ReadsAfterWrites.of_existing
    intro e occurs a read
    have present : stripEvent e ∈ restore.map stripEvent := List.mem_map.mpr ⟨e, occurs, rfl⟩
    rw [finish] at present
    obtain ⟨site, listed, image⟩ := List.mem_map.mp present
    have same : site.reads = e.reads := congrArg Event.reads image
    obtain ⟨save, inserted, wrote⟩ := restore_reads_saved listed (same.symm ▸ read)
    have observed : save.atBase base ∈ first.map stripEvent := by
      rw [start]
      exact List.mem_map.mpr ⟨save, inserted, rfl⟩
    obtain ⟨actual, happened, matchSave⟩ := List.mem_map.mp observed
    have saved : actual.writes = save.writes := congrArg Event.writes matchSave
    exact Or.inr (Or.inr (Or.inr (written_history_member.mpr (Or.inl
      (written_history_member.mpr (Or.inl (written_history_member.mpr
        (Or.inr ⟨actual, happened, saved.symm ▸ wrote⟩))))))))

private theorem all_sp_at {rows : List (CPU × Op)} {stack : Addr} {count : Nat}
    (values : rows.map (fun row => (observation row.2 row.1).sp) = List.replicate count stack)
    {event : Event} (occurs : event ∈ rows.map (fun row => observation row.2 row.1)) :
    event.sp = stack := by
  obtain ⟨row, seen, rfl⟩ := List.mem_map.mp occurs
  have atStack : (observation row.2 row.1).sp ∈ rows.map (fun row => (observation row.2 row.1).sp) :=
    List.mem_map.mpr ⟨row, seen, rfl⟩
  rw [values] at atStack
  exact List.eq_of_mem_replicate atStack

theorem encode_wrapper_stack_access {p : Placement} {c : Call} {s : CPU} (serial : EncodeSerial p c s)
    (start : serial.startRows = positionRows s encodeFrameEnter)
    (finish : serial.restoreRows = positionRows serial.beforeRestore encodeFrameExitPrefix)
    (pop : serial.beforeReturn = beforeEncodeReturn serial.beforeRestore)
    (entryPC : s.pc = Routine.encode.address p.code.base)
    (top : s.reg 2#5 = p.stack.base + BitVec.ofNat 64 p.stack.bytes)
    (bytes : p.stack.bytes = 48)
    (inner : serial.beforeMeasure.reg 2#5 = p.stack.base)
    (endSP : serial.beforeRestore.reg 2#5 = p.stack.base)
    (middle : ∀ e ∈ serial.bodyRows.map (fun row => observation row.2 row.1), e.sp = p.stack.base) :
    ∀ e ∈ serial.events, ∀ rest, StackAccess p.stack e rest := by
  have allocated : s.reg 2#5 - 48#64 = p.stack.base := by rw [top, bytes, BitVec.add_sub_cancel]
  have sizeFits : p.stack.bytes < 2^64 := by rw [bytes]; decide
  have first := (encode_frame_start_views s entryPC allocated).2
  have last := (encode_frame_restore_views serial.beforeRestore serial.reachedRestore endSP).2
  have phases : positionRows serial.beforeRestore encodeFrameExit =
      serial.restoreRows ++ [(serial.beforeReturn,measureRet)] := by rw [finish, pop]; rfl
  rw [phases, List.map_append, List.map_singleton] at last
  have lastParts := List.append_inj' last (by rfl)
  intro e member rest
  simp only [EncodeSerial.events, List.mem_append, List.mem_singleton] at member
  rcases member with beginning | measuring | emitting | restoring | rfl
  · rw [start] at beginning
    change e ∈ observation encodeFrameEnter[0].2 s ::
      (positionRows (encodeFrameEnter[0].2.step s) (encodeFrameEnter.drop 1)).map
        (fun row => observation row.2 row.1) at beginning
    rcases List.mem_cons.mp beginning with rfl | tail
    · exact stack_access_no_data top sizeFits rfl rest
    · exact stack_access_live_frame (all_sp_at (List.cons.inj first).2 tail) rest
  · exact stack_access_live_frame ((serial.measurePath.measure_observed_sp e measuring).trans inner) rest
  · exact stack_access_live_frame (middle e emitting) rest
  · exact stack_access_live_frame (all_sp_at lastParts.1 restoring) rest
  · apply stack_access_no_data _ sizeFits rfl rest
    simpa only [bytes] using (List.cons.inj lastParts.2).1

private theorem middle_sp_vector {events : List Event} {sp : Addr}
    (atStack : ∀ e ∈ events, e.sp = sp) : events.map Event.sp = List.replicate events.length sp := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, atStack e List.mem_cons_self,
      ih (fun x seen => atStack x (List.mem_cons_of_mem _ seen))]

theorem encode_wrapper_sp_vector {p : Placement} {c : Call} {s : CPU} (serial : EncodeSerial p c s)
    (start : serial.startRows = positionRows s encodeFrameEnter)
    (finish : serial.restoreRows = positionRows serial.beforeRestore encodeFrameExitPrefix)
    (pop : serial.beforeReturn = beforeEncodeReturn serial.beforeRestore)
    (entryPC : s.pc = Routine.encode.address p.code.base)
    (top : s.reg 2#5 = p.stack.base + BitVec.ofNat 64 p.stack.bytes)
    (bytes : p.stack.bytes = 48)
    (inner : serial.beforeMeasure.reg 2#5 = p.stack.base)
    (endSP : serial.beforeRestore.reg 2#5 = p.stack.base)
    (middle : ∀ e ∈ serial.bodyRows.map (fun row => observation row.2 row.1), e.sp = p.stack.base) :
    serial.events.map Event.sp = (p.stack.base + 48#64) ::
      (List.replicate (serial.events.length - 2) p.stack.base ++ [p.stack.base + 48#64]) := by
  have top' : s.reg 2#5 = p.stack.base + 48#64 := by rw [top, bytes]
  have allocated : s.reg 2#5 - 48#64 = p.stack.base := by rw [top', BitVec.add_sub_cancel]
  have first := (encode_frame_start_views s entryPC allocated).2
  rw [← start, top'] at first
  have last := (encode_frame_restore_views serial.beforeRestore serial.reachedRestore endSP).2
  have phases : positionRows serial.beforeRestore encodeFrameExit =
      serial.restoreRows ++ [(serial.beforeReturn,measureRet)] := by rw [finish, pop]; rfl
  rw [phases, List.map_append, List.map_singleton] at last
  have measure := middle_sp_vector (fun e hit => (serial.measurePath.measure_observed_sp e hit).trans inner)
  have body := middle_sp_vector middle
  have lenStart : serial.startRows.length = 11 := by rw [start]; rfl
  have lenRestore : serial.restoreRows.length = 6 := by rw [finish]; rfl
  have len : serial.events.length - 2 = 10 + (serial.measureRows.length + (serial.bodyRows.length + 6)) := by
    simp only [EncodeSerial.events, List.length_append, List.length_map, List.length_singleton,
      lenStart, lenRestore]
    omega
  rw [len]
  unfold EncodeSerial.events
  simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def, List.length_map] at measure body ⊢
  rw [first, measure, body, last]
  simp only [List.cons_append, ← List.append_assoc, List.replicate_append_replicate, Nat.add_assoc]

#print axioms encode_wrapper_read_history
#print axioms encode_wrapper_stack_access
#print axioms encode_wrapper_sp_vector

end Rlp.RISCV64
