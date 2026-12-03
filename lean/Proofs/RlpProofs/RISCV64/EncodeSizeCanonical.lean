import RlpProofs.RISCV64.EncodeSizeStackTrace
import RlpProofs.RISCV64.EncodeSizeTailStack
import RlpProofs.RISCV64.EncodeSizeSafety
import RlpProofs.RISCV64.EncodeSizeHistory

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Authority Region)
open Rlp.Baseline (Event Placement SafeTrace)
open Rlp.Layout Rlp.Reference

noncomputable def encodeSizeTraceModel
    (p : Placement) (items data scratch out : Region) (io bo : Nat) (rs : Array Record) (payload : ByteArray) :
    List Event :=
  let start := Routine.encodeSize.address p.code.base
  (encodeSizeStartEvents p.stack.base).map (MeasureEventSite.atBase start) ++
    ((measureCallEvents items data scratch io bo rs payload).map
      (MeasureEventSite.atBase (Routine.measure.address p.code.base)) ++
      ((encodeSizeFinishEvents rs payload scratch out).map (MeasureEventSite.atBase start) ++
        (encodeSizeRestoreEvents p.stack.base).map (MeasureEventSite.atBase start)))

theorem encode_size_trace_model_public (p : Placement) (items data scratch out : Region)
    (io bo : Nat) {rs : Array Record} {left right : ByteArray}
    (same : SameEncodingShape rs left right) :
    encodeSizeTraceModel p items data scratch out io bo rs left =
      encodeSizeTraceModel p items data scratch out io bo rs right := by
  simp only [encodeSizeTraceModel, measure_call_events_public items data scratch io bo same,
    encode_size_finish_events_public scratch out same]

theorem EncodeSizeTraceWitness.details {p : Placement} {auth : Authority} {s : State}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {payload : ByteArray}
    {serial : EncodeSizeSerial p (.encodeSize items data scratch out io bo rs payload) s.cpu}
    (w : EncodeSizeTraceWitness serial)
    (entry : Entry (.encodeSize items data scratch out io bo rs payload) p auth s)
    (valid : (Call.encodeSize items data scratch out io bo rs payload).valid s.cpu.mem.read8)
    (place : p.valid (.encodeSize items data scratch out io bo rs payload) auth)
    (stackBytes : p.stack.bytes = 32) :
    serial.events.map stripEvent = encodeSizeTraceModel p items data scratch out io bo rs payload ∧
      serial.events.map Event.sp =
        (p.stack.base + 32#64) :: (List.replicate (serial.events.length - 2) p.stack.base ++
          [p.stack.base + 32#64]) ∧
      SafeTrace (.encodeSize items data scratch out io bo rs payload) p auth [] serial.events := by
  have first := w.starts
  have restore := w.restores
  have pop := w.closes
  have startPC : s.cpu.pc = Routine.encodeSize.address p.code.base := entry.pc
  have top : s.cpu.reg 2#5 = p.stack.base + 32#64 := by rw [entry.sp, stackBytes]
  have wf : WellFormed rs payload := valid.1.2.2.1
  have middle : ∀ e ∈ serial.sizeRows.map (fun row => observation row.2 row.1), e.sp = p.stack.base := by
    intro e seen
    exact (w.routineTail.stack_at e seen).trans
      ((serial.measurePath.measure_saved (r := 2#5) (by decide)).trans w.measureSP)
  have block1 : blockObservations serial.startRows =
      (encodeSizeStartEvents p.stack.base).map (MeasureEventSite.atBase (Routine.encodeSize.address p.code.base)) := by
    rw [first]
    exact encode_size_prologue_event_blocks s.cpu startPC w.allocated
  have block3 := encode_size_tail_event_blocks wf serial.reachedContinuation w.rootPtr w.resultPtr
    w.innerWords w.innerStatus w.routineTail
  have block4 : blockObservations (serial.restoreRows ++ [(serial.beforeReturn,measureRet)]) =
      (encodeSizeRestoreEvents p.stack.base).map (MeasureEventSite.atBase (Routine.encodeSize.address p.code.base)) := by
    rw [restore, pop]
    have phases : positionRows serial.beforeRestore encodeSizeEpiloguePrefix ++
        [(beforeEncodeSizeRet serial.beforeRestore,measureRet)] = positionRows serial.beforeRestore encodeSizeEpilogue := rfl
    rw [phases]
    exact encode_size_restore_event_blocks _ serial.reachedRestore w.restoreSP
  have last : (serial.restoreRows.map (fun row => observation row.2 row.1) ++
      [observation measureRet serial.beforeReturn]).map stripEvent =
      (encodeSizeRestoreEvents p.stack.base).map (MeasureEventSite.atBase (Routine.encodeSize.address p.code.base)) := by
    simpa only [blockObservations, List.map_append, List.map_cons, List.map_nil, List.map_map] using block4
  have safety : ReadsAfterWrites (.encodeSize items data scratch out io bo rs payload) p [] serial.events := by
    unfold EncodeSizeSerial.events
    exact encode_size_read_history (out := out)
      (first := serial.startRows.map (fun row => observation row.2 row.1))
      (nested := serial.measureRows.map (fun row => observation row.2 row.1))
      (middle := serial.sizeRows.map (fun row => observation row.2 row.1))
      (ending := serial.restoreRows.map (fun row => observation row.2 row.1))
      (ret := observation measureRet serial.beforeReturn) wf
      (by simpa only [blockObservations, List.map_map] using block1)
      (by simpa only [blockObservations, List.map_map] using w.innerEvents)
      (by simpa only [blockObservations, List.map_map] using block3)
      last w.innerHistory
  have stk := encode_size_stack_trace serial first restore pop w.allocated entry.sp stackBytes
    w.measureSP w.restoreSP middle
  refine ⟨?_, ?_, serial.safe entry place safety stk⟩
  · unfold EncodeSizeSerial.events
    simp only [List.map_append, List.map_map]
    simp only [List.map_append, List.map_map] at last
    change blockObservations serial.startRows ++ (blockObservations serial.measureRows ++
      (blockObservations serial.sizeRows ++ _)) = _
    rw [block1, w.innerEvents, block3, last] <;> rfl
  · rw [encode_size_sp_split serial first restore pop w.allocated w.measureSP w.restoreSP middle, top]
    have lenStart : serial.startRows.length = 7 := by rw [first] <;> rfl
    have lenRestore : serial.restoreRows.length = 4 := by rw [restore] <;> rfl
    have len : serial.events.length - 2 = 6 + (serial.measureRows.length + (serial.sizeRows.length + 4)) := by
      simp only [EncodeSizeSerial.events, List.length_append, List.length_map, List.length_singleton,
        lenStart, lenRestore]
      omega
    rw [len]
    simp only [List.cons_append, ← List.append_assoc, List.replicate_append_replicate, Nat.add_assoc]

#print axioms EncodeSizeTraceWitness.details

end Rlp.RISCV64
