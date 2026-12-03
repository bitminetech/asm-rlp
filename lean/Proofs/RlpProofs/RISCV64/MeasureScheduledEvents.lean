import RlpProofs.RISCV64.MeasureCallerEvents
import RlpProofs.RISCV64.MeasureShortEvents
import RlpProofs.RISCV64.MeasureCallerScope

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Authority Memory Preserves Region)
open Crypto.Keccak256 (byteLength)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event Placement)

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem measure_scheduled_events {p : Placement} {auth : Authority} {state final : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    {advance : Nat → Memory → Memory} {events : List Event}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (preserves : Preserves (p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data)) advance)
    (actual : target.run p auth advance (2048 * (1 + rs.size)) state = some (final, events)) :
    events.map stripEvent = (measureCallEvents items dataRegion scratch itemsOff dataOff rs data).map
      (MeasureEventSite.atBase (Routine.measure.address p.code.base)) ∧
    (∀ e ∈ events, e.sp = state.cpu.reg 2#5) := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  by_cases short : scratch.bytes < scratchSize rs.size
  · obtain ⟨out, trace, ran, shape, stack⟩ := measure_native_short_events valid place machine short preserves
    have same : events = trace := congrArg Prod.snd (Option.some.inj (actual.symm.trans ran))
    rw [same]
    exact ⟨shape, stack⟩
  · have capacity := Nat.le_of_not_gt short
    obtain ⟨rows, before, exit, serial, path, fuel, atRet, finalStep, caller, _, _⟩ :=
      measure_abi_trace_frame valid place machine capacity
    have complete : ControlPath .measure p.code.base state.cpu (rows ++ [(before, measureRet)]) serial := by
      rw [finalStep]
      exact path.append (.cons atRet exit.sites.2 (.nil _))
    obtain ⟨permittedRows, permittedFinal, permittedPath, permittedRet, authorized⟩ :=
      measure_abi_operand_scope valid place machine capacity
    obtain ⟨canonicalRows, canonicalFinal, canonicalPath, canonicalRet, eventsShape⟩ :=
      measure_abi_event_sites valid place machine capacity
    have outside (off : Nat) (fits : off < byteLength Routine.measure.instructions + 2) :
        p.returnAddress ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off := by
      intro same
      exact place.2.2.2.1 (same.symm ▸ machine.code .measure off fits)
    have sameScope := ControlPath.unique_exit complete permittedPath (by
      intro off fits
      rw [caller, permittedRet]
      exact ⟨outside off fits, outside off fits⟩)
    have sameShape := ControlPath.unique_exit complete canonicalPath (by
      intro off fits
      rw [caller, canonicalRet]
      exact ⟨outside off fits, outside off fits⟩)
    have scope : AuthorizedRows c p rows := by
      intro row observed
      exact authorized row (sameScope.1 ▸ List.mem_append_left _ observed)
    have dataPerms := machine.data_grants place path scope
    obtain ⟨out, ran, _, _⟩ :=
      path.runArchSail machine exit.sites.2 atRet place.2.2.2.1 finalStep.symm caller dataPerms preserves fuel
    have concrete : events = (rows.map fun row => observation row.2 row.1) ++ [observation measureRet before] :=
      congrArg Prod.snd (Option.some.inj (actual.symm.trans ran))
    have whole : events = (rows ++ [(before,measureRet)]).map (fun row => observation row.2 row.1) := by
      rw [concrete, List.map_append]
      rfl
    constructor
    · rw [whole, List.map_map, show rows ++ [(before,measureRet)] = canonicalRows from sameShape.1]
      exact eventsShape
    · rw [whole]
      exact complete.measure_observed_sp

#print axioms measure_scheduled_events

end Rlp.RISCV64
