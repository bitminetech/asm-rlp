import RlpProofs.RISCV64.EncodeWrapperSafety

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Authority)
open Rlp.Baseline (Placement Event SafeTrace)
open Rlp.Layout (Call)

/-- The wrapper discharges the native entry and return obligations around
the measured and emitted instruction sequences, both of which may be empty. -/
theorem EncodeSerial.trace_parts {c : Call} {p : Placement} {s : State} {a : Authority}
    (path : EncodeSerial p c s.cpu) (entry : Entry c p a s) (place : p.valid c a)
    (entryPC : s.cpu.pc = Routine.encode.address p.code.base)
    (bytes : p.stack.bytes = 48)
    (beginRows : path.startRows = positionRows s.cpu encodeFrameEnter)
    (endRows : path.restoreRows = positionRows path.beforeRestore encodeFrameExitPrefix)
    (pop : path.beforeReturn = beforeEncodeReturn path.beforeRestore)
    (innerSP : path.beforeMeasure.reg 2#5 = p.stack.base)
    (endSP : path.beforeRestore.reg 2#5 = p.stack.base)
    (bodySP : ∀ e ∈ path.bodyRows.map (fun row => observation row.2 row.1), e.sp = p.stack.base)
    (measureHistory : ∀ prior, ReadsAfterWrites c p prior (path.measureRows.map fun row => observation row.2 row.1))
    (bodyHistory : ReadsAfterWrites c p
      ((path.measureRows.map (fun row => observation row.2 row.1)).foldl (fun w e => e.writes ++ w)
        ((path.startRows.map (fun row => observation row.2 row.1)).foldl (fun w e => e.writes ++ w) []))
      (path.bodyRows.map fun row => observation row.2 row.1)) :
    path.events.map stripEvent =
        (encodeStartEvents p.stack.base).map (MeasureEventSite.atBase (Routine.encode.address p.code.base)) ++
          (blockObservations path.measureRows ++ (blockObservations path.bodyRows ++
            (encodeRestoreEvents p.stack.base).map (MeasureEventSite.atBase (Routine.encode.address p.code.base)))) ∧
      path.events.map Event.sp = (p.stack.base + 48#64) ::
        (List.replicate (path.events.length - 2) p.stack.base ++ [p.stack.base + 48#64]) ∧
      SafeTrace c p a [] path.events := by
  have allocated := (encode_frame_base entry bytes).1
  have start := (encode_frame_start_views s.cpu entryPC allocated).1
  have finish := (encode_frame_restore_views path.beforeRestore path.reachedRestore endSP).1
  rw [← beginRows] at start
  have phases : positionRows path.beforeRestore encodeFrameExit =
      path.restoreRows ++ [(path.beforeReturn,measureRet)] := by rw [endRows, pop]; rfl
  rw [phases] at finish
  have start' : (path.startRows.map (fun row => observation row.2 row.1)).map stripEvent =
      (encodeStartEvents p.stack.base).map (MeasureEventSite.atBase (Routine.encode.address p.code.base)) := by
    simpa only [blockObservations, List.map_map] using start
  have finish' : ((path.restoreRows.map (fun row => observation row.2 row.1)) ++
      [observation measureRet path.beforeReturn]).map stripEvent =
      (encodeRestoreEvents p.stack.base).map (MeasureEventSite.atBase (Routine.encode.address p.code.base)) := by
    simpa only [blockObservations, List.map_append, List.map_singleton, List.map_map] using finish
  have history : ReadsAfterWrites c p [] path.events :=
    encode_wrapper_read_history start' finish' measureHistory bodyHistory
  refine ⟨?_, encode_wrapper_sp_vector path beginRows endRows pop entryPC entry.sp bytes innerSP endSP bodySP,
    path.safe entry place history
      (encode_wrapper_stack_access path beginRows endRows pop entryPC entry.sp bytes innerSP endSP bodySP)⟩
  unfold EncodeSerial.events
  simp only [List.map_append, List.map_map, List.map_singleton] at finish' ⊢
  change blockObservations path.startRows ++ (blockObservations path.measureRows ++
    (blockObservations path.bodyRows ++ _)) = _
  rw [start, finish']

#print axioms EncodeSerial.trace_parts

end Rlp.RISCV64
