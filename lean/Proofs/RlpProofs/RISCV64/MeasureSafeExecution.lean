import RlpProofs.RISCV64.MeasureNative
import RlpProofs.RISCV64.MeasureNativeShort
import RlpProofs.RISCV64.MeasureCallerHistory
import RlpProofs.RISCV64.MeasureCallerScope

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Authority Preserves Memory)
open Crypto.Keccak256 (byteLength)
open Rlp.Reference Rlp.Layout

/-- RV64 functional execution of the linked measurement routine under an
    arbitrary environment that preserves the caller's footprint.
    Permission and placement follow from the admitted call and entry. -/
theorem measure_safe_execution {p : Rlp.Baseline.Placement} {auth : Authority} {state : State}
    {items dataRegion scratch : Crypto.Baseline.Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (noStack : p.stack.bytes = 0)
    {advance : Nat → Memory → Memory}
    (preserves : Preserves (p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data)) advance) :
    ∃ final trace,
      target.run p auth advance (2048 * (1 + rs.size)) state = some (final, trace) ∧
      trace.length ≤ 2048 * (1 + rs.size) ∧ target.returned p state final ∧
      (Call.measure items dataRegion scratch itemsOff dataOff rs data).resultAt
        (target.memory final) (target.status final) ∧
      (∀ a, p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data) a →
        ¬scratch.Contains a → final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      (advance = (fun _ bytes => bytes) →
        ∀ a, ¬scratch.Contains a → final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      Rlp.Baseline.SafeTrace (.measure items dataRegion scratch itemsOff dataOff rs data) p auth [] trace ∧
      target.callsAndEffects .measure state trace ∧ target.timing state trace ∧
      target.disclosures (Call.measure items dataRegion scratch itemsOff dataOff rs data) state final trace := by
  have resultAt (out : State) (result : MeasurementResult scratch rs data out) :
      (Call.measure items dataRegion scratch itemsOff dataOff rs data).resultAt
        (target.memory out) (target.status out) := by
    simp only [Call.resultAt]
    unfold MeasurementResult at result
    cases h : rlp_measure rs data scratch.bytes <;> rw [h] at result <;> exact result
  have disclose (out : State) (events : List Rlp.Baseline.Event)
      (result : MeasurementResult scratch rs data out)
      (header : ∀ a, (Crypto.Baseline.Region.mk scratch.base 8).Contains a →
        out.cpu.mem.read8 a = state.cpu.mem.read8 a) :
      target.disclosures (Call.measure items dataRegion scratch itemsOff dataOff rs data) state out events :=
    ⟨resultAt out result, header⟩
  by_cases short : scratch.bytes < scratchSize rs.size
  · obtain ⟨out, trace, ran, count, returns, result, frame, outside, calls, timing, header, safety⟩ :=
      measure_native_short valid place machine short preserves
    exact ⟨out, trace, ran, by omega, returns, resultAt out result, fun a held _ => frame a held,
      fun idle a _ => congrArg (·.read8 a) (outside idle), safety noStack, calls, timing, disclose out trace result header⟩
  · have capacity := Nat.le_of_not_gt short
    obtain ⟨chosen, before, serial, trace, done, compute⟩ :=
      measure_native_of_operand_scope valid place machine capacity
    obtain ⟨allRows, after, pathScoped, returned, grants⟩ := measure_abi_operand_scope valid place machine capacity
    have noEntry (off : Nat) (fits : off < byteLength Routine.measure.instructions + 2) :
        p.returnAddress ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off := by
      intro same
      exact place.2.2.2.1 (same.symm ▸ machine.code .measure off fits)
    have lastOutside : ∀ off < byteLength Routine.measure.instructions + 2,
        serial.pc ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off ∧
        after.pc ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off := by
      intro off fits
      rw [done, returned]
      exact ⟨noEntry off fits, noEntry off fits⟩
    obtain ⟨sameRows, _⟩ := ControlPath.unique_exit trace pathScoped lastOutside
    have authorized : AuthorizedRows (.measure items dataRegion scratch itemsOff dataOff rs data) p chosen := by
      intro row observed
      exact grants row (sameRows ▸ List.mem_append_left _ observed)
    obtain ⟨safeRows, safeFinal, safePath, safeRet, tracked, _⟩ :=
      measure_abi_read_history valid place machine capacity
    have historyOutside : ∀ off < byteLength Routine.measure.instructions + 2,
        serial.pc ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off ∧
        safeFinal.pc ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off := by
      intro off fits
      rw [done, safeRet]
      exact ⟨noEntry off fits, noEntry off fits⟩
    obtain ⟨scheduledRows, _⟩ := ControlPath.unique_exit trace safePath historyOutside
    rw [← scheduledRows] at tracked
    obtain ⟨out, events, ran, count, returns, calls, timing, header, frame, idle, result, safety⟩ :=
      compute advance preserves authorized
    exact ⟨out, events, ran, count, returns, resultAt out result, frame, idle, safety tracked noStack, calls, timing,
      disclose out events result header⟩

#print axioms measure_safe_execution

end Rlp.RISCV64
