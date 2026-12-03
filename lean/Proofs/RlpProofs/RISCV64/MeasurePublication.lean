import RlpProofs.RISCV64.MeasureNativeShort
import RlpProofs.RISCV64.MeasureCallerHistory
import RlpProofs.RISCV64.MeasureCallerScope
import RlpProofs.MeasureWrittenRange

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Authority Memory Preserves Region)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event Placement)

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

/-- For a completed scheduled measurement, exactly the public suffix slots
    contain their computed lengths. The caller's other scratch bytes agree with
    the corresponding entry bytes, including partial failure. -/
theorem measure_publication {p : Placement} {auth : Authority} {state final : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    {advance : Nat → Memory → Memory} {events : List Event}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (preserves : Preserves (p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data)) advance)
    (actual : target.run p auth advance (2048 * (1 + rs.size)) state = some (final, events)) :
    MeasuredSuffix final.cpu scratch.base rs data (measureCallCutoff rs data scratch.bytes) ∧
    (∀ a, scratch.Contains a →
      ¬writtenSlotRange scratch.base (measureCallCutoff rs data scratch.bytes) rs.size a →
      final.cpu.mem.read8 a = state.cpu.mem.read8 a) := by
  let call := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have held (addr : Addr) (inside : scratch.Contains addr) : p.footprint call addr :=
    ⟨scratch, by simp [call, Call.inputs, Call.mutableRegions], inside⟩
  by_cases short : scratch.bytes < scratchSize rs.size
  · obtain ⟨out, trace, ran, _, _, _, kept, _⟩ := measure_native_short valid place machine short preserves
    have same : final = out := congrArg Prod.fst (Option.some.inj (actual.symm.trans ran))
    subst out
    constructor
    · rw [measureCallCutoff, if_pos short]
      intro j lower upper
      omega
    · exact fun _ inside _ => kept _ (held _ inside)
  · have capacity := Nat.le_of_not_gt short
    obtain ⟨rows, before, exit, serial, path, fuel, atRet, finalStep, caller, _, _⟩ :=
      measure_abi_trace_frame valid place machine capacity
    have complete : ControlPath .measure p.code.base state.cpu (rows ++ [(before, measureRet)]) serial := by
      rw [finalStep]
      exact path.append (.cons atRet exit.sites.2 (.nil _))
    obtain ⟨permittedRows, permittedFinal, permittedPath, permittedRet, authorized⟩ :=
      measure_abi_operand_scope valid place machine capacity
    obtain ⟨publishRows, publishFinal, publishPath, publishRet, _, words, untouched⟩ :=
      measure_abi_read_history valid place machine capacity
    have outside (off : Nat) (fits : off < byteLength Routine.measure.instructions + 2) :
        p.returnAddress ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off := by
      intro same
      exact place.2.2.2.1 (same.symm ▸ machine.code .measure off fits)
    have sameScope := ControlPath.unique_exit complete permittedPath (by
      intro off fits
      rw [caller, permittedRet]
      exact ⟨outside off fits, outside off fits⟩)
    have sameResult := ControlPath.unique_exit complete publishPath (by
      intro off fits
      rw [caller, publishRet]
      exact ⟨outside off fits, outside off fits⟩)
    have scope : AuthorizedRows call p rows := by
      intro row observed
      exact authorized row (sameScope.1 ▸ List.mem_append_left _ observed)
    have dataPerms := machine.data_grants place path scope
    obtain ⟨out, ran, agreement, _⟩ :=
      path.runArchSail machine exit.sites.2 atRet place.2.2.2.1 finalStep.symm caller dataPerms preserves fuel
    have force : final = out := congrArg Prod.fst (Option.some.inj (actual.symm.trans ran))
    subst out
    have copied (a : Addr) (inside : scratch.Contains a) :
        final.cpu.mem.read8 a = publishFinal.mem.read8 a := by
      rw [← sameResult.2]
      exact read8_of_cell _ (agreement.memory _ (held _ inside)).symm
    constructor
    · intro j lower upper
      obtain ⟨fits, lanes⟩ := words j lower upper
      refine ⟨fits, fun lane => ?_⟩
      have inside := caller_region_contains_offset scratch valid.2.2.2.1 (8 + 8 * j + lane.val) (by
        have small := lane.isLt
        unfold scratchSize at capacity
        omega)
      rw [copied _ inside]
      exact lanes lane
    · intro a inside notWritten
      exact (copied a inside).trans (read8_of_cell a (untouched a notWritten))

#print axioms measure_publication

end Rlp.RISCV64
