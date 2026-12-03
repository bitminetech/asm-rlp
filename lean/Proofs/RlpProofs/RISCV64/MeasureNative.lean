import RlpProofs.RISCV64.CompleteSail
import RlpProofs.RISCV64.DataGrants
import RlpProofs.RISCV64.MeasurePreserves
import RlpProofs.RISCV64.MeasureABIFrame
import RlpProofs.RISCV64.MeasureScratchHeader
import RlpProofs.RISCV64.ControlEffects
import RlpProofs.RISCV64.ScopedControl
import RlpProofs.RISCV64.ObservationSafety
import RlpProofs.RISCV64.MeasureStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Memory Preserves Region)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- Numeric reference result and the exact words published by measurement. -/
def MeasurementResult (scratch : Region) (rs : Array Record) (data : ByteArray) (out : State) : Prop :=
  match rlp_measure rs data scratch.bytes with
  | .ok expected => target.status out = 0 ∧ LengthsAt out.cpu.mem.read8 scratch expected
  | .error err => target.status out = err.code

/-- The algorithm constructs a concrete linked trace from the ABI call. To
    realize it on Sail, the supplied operand scope proves that its data
    requests are authorized by the caller's buffers. The external schedule
    may modify unborrowed bytes between any two retirements. -/
theorem measure_native_of_operand_scope {p : Rlp.Baseline.Placement} {auth : Authority} {state : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (capacity : scratchSize rs.size ≤ scratch.bytes) :
    ∃ rows : List (CPU × Op),
      (∃ before serial, ControlPath .measure p.code.base state.cpu
        (rows ++ [(before, measureRet)]) serial ∧ serial.pc = p.returnAddress ∧
        (∀ (advance : Nat → Memory → Memory),
          Preserves (p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data)) advance →
          AuthorizedRows (.measure items dataRegion scratch itemsOff dataOff rs data) p rows →
          ∃ out trace, target.run p auth advance (2048 * (1 + rs.size)) state = some (out, trace) ∧
            trace.length ≤ 2048 * (1 + rs.size) ∧ target.returned p state out ∧
            target.callsAndEffects .measure state trace ∧ target.timing state trace ∧
            (∀ a, (Region.mk scratch.base 8).Contains a → out.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
            (∀ a, p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data) a →
              ¬scratch.Contains a → out.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
            (advance = (fun _ bytes => bytes) →
              ∀ a, ¬scratch.Contains a → out.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
            MeasurementResult scratch rs data out ∧
            (ReadsAfterWrites (.measure items dataRegion scratch itemsOff dataOff rs data) p []
              ((rows ++ [(before, measureRet)]).map (fun row => observation row.2 row.1)) →
              p.stack.bytes = 0 →
              Rlp.Baseline.SafeTrace (.measure items dataRegion scratch itemsOff dataOff rs data) p auth [] trace))) := by
  obtain ⟨rows, before, exit, serial, path, budget, beforeRet, left, caller, frame, result⟩ :=
    measure_abi_trace_frame valid place machine capacity
  have complete : ControlPath .measure p.code.base state.cpu (rows ++ [(before, measureRet)]) serial := by
    rw [left]
    exact path.append (.cons beforeRet exit.sites.2 (.nil _))
  refine ⟨rows, before, serial, complete, caller, ?_⟩
  intro advance preserves dataScope
  have permissions := machine.data_grants place path dataScope
  obtain ⟨out, actual, related, matched⟩ :=
    path.runArchSail machine exit.sites.2 beforeRet place.2.2.2.1 left.symm caller permissions preserves budget
  have covered : AuthorizedRows (.measure items dataRegion scratch itemsOff dataOff rs data) p
      (rows ++ [(before, measureRet)]) := by
    have first : AuthorizedRows (.measure items dataRegion scratch itemsOff dataOff rs data) p rows := dataScope
    apply first.append
    intro row seen a accessed
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [Access.fetch before.pc 2] at accessed
    obtain rfl := List.mem_singleton.mp accessed
    exact True.intro
  have actualGrants := machine.data_grants place complete covered
  have permitted := complete.all_grants machine (fun row h a h' data => (actualGrants row h a h' data).1)
  refine ⟨out, _, actual, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using budget
  · constructor
    · rw [matched.regs.pc, ← related.pc, caller]
    · intro reg kept
      rw [matched.regs.gprs, machine.view.regs.gprs]
      congr 1
      have serialReg : serial.reg reg = before.reg reg := by
        rw [left]
        exact measure_frame_op _ _ _ (by
          change reg ∉ ([] : List Crypto.RISCV64.Reg)
          simp)
      have same : out.cpu.reg reg = serial.reg reg := by simp [CPU.reg, related.registers]
      exact same.trans (serialReg.trans (path.measure_saved kept))
  · have pc : state.cpu.pc = Routine.measure.address p.code.base := machine.pc
    simpa only [List.map_append, List.map_cons, List.map_nil] using complete.measure_effects pc
  · simpa only [List.map_append, List.map_cons, List.map_nil] using
      complete.timing machine.image machine.board.decode permitted
  · intro addr header
    have initial : Sized state.cpu.mem.read8 scratch := valid.2.2.2
    obtain ⟨inside, intact⟩ := scratch_header_frame initial capacity frame header
    have held : p.footprint (.measure items dataRegion scratch itemsOff dataOff rs data) addr :=
      ⟨scratch, by simp [Call.inputs, Call.mutableRegions], inside⟩
    exact (read8_of_cell addr (related.memory addr held).symm).trans intact
  · intro addr held outside
    have slots := outside_scratch_outside_slots scratch rs.size valid.2.2.2.1 capacity outside
    exact read8_of_cell addr ((related.memory addr held).symm.trans (frame addr slots))
  · intro idle addr outside
    obtain ⟨final, direct, _⟩ :=
      path.runIdleSail machine exit.sites.2 beforeRet place.2.2.2.1 left.symm caller permissions budget
    have equality : out.cpu = serial := by
      rw [idle, direct] at actual
      exact (congrArg (fun value : State × List Event => value.1.cpu) (Option.some.inj actual)).symm
    rw [equality]
    exact read8_of_cell addr (frame addr (outside_scratch_outside_slots scratch rs.size valid.2.2.2.1 capacity outside))
  · have status : target.status out = (serial.reg 10#5).toNat := by
      change ((readGpr out.machine 10#5).getD 0).toNat = _
      rw [matched.regs.gprs]
      have same : out.cpu.reg 10#5 = serial.reg 10#5 := by simp [CPU.reg, related.registers]
      simp [same]
    unfold MeasurementResult
    cases readback : rlp_measure rs data scratch.bytes with
    | error err =>
      rw [readback] at result
      rw [status, result]
      have code : err.code < 2^64 := by cases err <;> decide
      exact Nat.mod_eq_of_lt code
    | ok expected =>
      rw [readback] at result
      have size : expected.size = rs.size := by
        rw [measure_sufficient rs data _ capacity] at readback
        split at readback
        · cases readback
        · obtain rfl := Except.ok.inj readback
          exact lengths_size _ _
      have header : Sized state.cpu.mem.read8 scratch := valid.2.2.2
      have serialHeader : Sized serial.mem.read8 scratch := scratch_header_preserved header capacity frame
      have translated : Sized out.cpu.mem.read8 scratch := by
        refine ⟨serialHeader.1, serialHeader.2.1, serialHeader.2.2.1, serialHeader.2.2.2.1, ?_⟩
        intro lane
        let a := scratch.base + BitVec.ofNat 64 (0 + lane.val)
        have inside : scratch.Contains a := by
          change scratch.Contains (scratch.base + BitVec.ofNat 64 (0 + lane.val))
          apply Crypto.ARM64.Imported.caller_region_contains_offset
          · exact header.1
          · have := lane.isLt
            have := header.2.2.1
            omega
        have held : p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data) a :=
          ⟨scratch, by simp [Call.mutableRegions, Call.inputs], inside⟩
        exact (read8_of_cell a (related.memory a held).symm).trans (serialHeader.2.2.2.2 lane)
      refine ⟨by rw [status, result.1]; rfl, translated, by simpa [size] using capacity, ?_⟩
      intro i
      have word := result.2 i
      refine ⟨word.1, fun lane => ?_⟩
      let addr := scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane.val)
      have scratchValid : scratch.Valid := valid.2.2.2.1
      have fit : 8 + 8 * i.val + lane.val < scratch.bytes := by
        have slot : i.val < rs.size := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq size)
        have part := lane.isLt
        unfold scratchSize at capacity
        omega
      have contained : scratch.Contains addr := by
        unfold Region.Valid at scratchValid
        unfold Region.Contains
        dsimp only [addr]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + 8 * i.val + lane.val < 2^64),
          Nat.mod_eq_of_lt (by omega : scratch.base.toNat + (8 + 8 * i.val + lane.val) < 2^64)]
        omega
      have scope : p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data) addr :=
        ⟨scratch, by simp [Call.mutableRegions, Call.inputs], contained⟩
      exact (read8_of_cell addr (related.memory addr scope).symm).trans (word.2 lane)

  · intro history noStack
    have code := complete.code_permissions machine.image machine.baseAligned (machine.code .measure)
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      complete.safe_observations place covered (fun row found => (code row found).2.2)
        (complete.measure_stack machine noStack) history

#print axioms measure_native_of_operand_scope

end Rlp.RISCV64
