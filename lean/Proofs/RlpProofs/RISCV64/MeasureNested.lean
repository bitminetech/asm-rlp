import RlpProofs.RISCV64.MeasureNestedTrace
import RlpProofs.RISCV64.MeasureNestedScope
import RlpProofs.RISCV64.MeasureNestedShort
import RlpProofs.RISCV64.MeasureNestedHistory
import RlpProofs.RISCV64.MeasureNestedEvents

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement)

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

/-- The leaf's first return uses the architectural continuation. Its complete
logical trace and scratch effects are independent of the outer caller link. -/
theorem measure_call_path {p : Placement} {s : CPU} {continuation : Addr}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid s.mem.read8)
    (machine : MeasureCallEntry p continuation items dataRegion scratch s)
    (leaves : ∀ off < byteLength Routine.measure.instructions + 2,
      continuation ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off) :
    let call := Call.measure items dataRegion scratch itemsOff dataOff rs data
    ∃ rows out, ControlPath .measure p.code.base s rows out ∧
      rows.length ≤ 2048 * (1 + rs.size) - 32 ∧ out.pc = continuation ∧
      AuthorizedRows call p rows ∧
      ReadsAfterWrites call p [] (rows.map fun row => observation row.2 row.1) ∧
      blockObservations rows = (measureCallEvents items dataRegion scratch itemsOff dataOff rs data).map
        (MeasureEventSite.atBase (Routine.measure.address p.code.base)) ∧
      (∀ q, ¬writtenSlotRange scratch.base (measureCallCutoff rs data scratch.bytes) rs.size q →
        out.mem.cells q = s.mem.cells q) ∧
      MeasuredSuffix out scratch.base rs data (measureCallCutoff rs data scratch.bytes) ∧
      (out.reg 10#5 = BitVec.ofNat 64 (match rlp_measure rs data scratch.bytes with
        | .ok _ => 0 | .error fault => fault.code)) := by
  by_cases short : scratch.bytes < scratchSize rs.size
  · obtain ⟨rows, out, path, len, linked, status, mem, grants, history, events⟩ :=
      measure_call_short valid machine short
    refine ⟨rows, out, path, by omega, linked, grants, history, events, ?_, ?_, ?_⟩
    · intro q _
      rw [mem]
    · intro j lower upper
      rw [measureCallCutoff, if_pos short] at lower
      omega
    · simpa only [measure_short rs data _ short] using status
  · have capacity := Nat.le_of_not_gt short
    obtain ⟨beforeRows, before, exit, out, prior, budget, atRet, step, linked, _, status⟩ :=
      measure_call_trace_frame valid machine capacity
    obtain ⟨scopedRows, scopedOut, scopedPath, scopedRet, authorized⟩ :=
      measure_call_operand_scope valid machine capacity
    obtain ⟨safeRows, safeOut, safePath, safeRet, history, words, sameMem⟩ :=
      measure_call_read_history valid machine capacity
    obtain ⟨eventRows, eventOut, eventPath, eventRet, canonical⟩ :=
      measure_call_event_sites valid machine capacity
    have full : ControlPath .measure p.code.base s (beforeRows ++ [(before,measureRet)]) out := by
      rw [step]
      exact prior.append (.cons atRet exit.sites.2 (.nil _))
    have scopedSame := ControlPath.unique_exit full scopedPath (by
      intro off fits
      rw [linked, scopedRet]
      exact ⟨leaves off fits, leaves off fits⟩)
    have safeSame := ControlPath.unique_exit full safePath (by
      intro off fits
      rw [linked, safeRet]
      exact ⟨leaves off fits, leaves off fits⟩)
    have eventSame := ControlPath.unique_exit full eventPath (by
      intro off fits
      rw [linked, eventRet]
      exact ⟨leaves off fits, leaves off fits⟩)
    refine ⟨_, out, full, ?_, linked, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.length_append, List.length_singleton] using budget
    · rwa [scopedSame.1]
    · rwa [safeSame.1]
    · rwa [eventSame.1]
    · rwa [safeSame.2]
    · rwa [safeSame.2]
    · cases effect : rlp_measure rs data scratch.bytes with
      | ok expected =>
        rw [effect] at status
        exact status.1
      | error fault =>
        rw [effect] at status
        exact status

#print axioms measure_call_path

end Rlp.RISCV64
