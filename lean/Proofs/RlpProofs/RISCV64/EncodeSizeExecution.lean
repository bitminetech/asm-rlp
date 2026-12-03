import RlpProofs.RISCV64.EncodeSizeNative
import RlpProofs.LayoutTransport
import RlpProofs.RISCV64.EncodeSizeCanonical

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Region Memory Preserves)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The linked size wrapper completes its nested measurement and its final
return on Sail under every environment preserving the declared caller loans. -/
theorem encode_size_execution {p : Placement} {auth : Authority} {state : State}
    {items data scratch out : Region} {ioff doff : Nat} {rs : Array Record} {payload : ByteArray}
    (valid : (Call.encodeSize items data scratch out ioff doff rs payload).valid state.cpu.mem.read8)
    (place : p.valid (.encodeSize items data scratch out ioff doff rs payload) auth)
    (entry : Entry (.encodeSize items data scratch out ioff doff rs payload) p auth state)
    (stackBytes : p.stack.bytes = 32) {advance : Nat → Memory → Memory}
    (keep : Preserves (p.footprint (.encodeSize items data scratch out ioff doff rs payload)) advance) :
    let call := Call.encodeSize items data scratch out ioff doff rs payload
    ∃ final trace, target.run p auth advance call.instructionBound state = some (final, trace) ∧
      trace.length ≤ call.instructionBound ∧ target.returned p state final ∧
      call.resultAt (target.memory final) (target.status final) ∧
      target.callsAndEffects .encodeSize state trace ∧ target.timing state trace ∧
      (∀ a, p.footprint call a → ¬p.stack.Contains a → ¬scratch.Contains a → ¬out.Contains a →
        final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      (advance = (fun _ bytes => bytes) →
        ∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬out.Contains a →
        final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      MeasuredSuffix final.cpu scratch.base rs payload (measureCallCutoff rs payload scratch.bytes) ∧
      (∀ a, scratch.Contains a →
        ¬writtenSlotRange scratch.base (measureCallCutoff rs payload scratch.bytes) rs.size a →
        final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      (∀ err, rlp_encode_size rs payload scratch.bytes = .error err →
        ∀ a, out.Contains a → final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      trace.map stripEvent = encodeSizeTraceModel p items data scratch out ioff doff rs payload ∧
      trace.map Rlp.Baseline.Event.sp = (p.stack.base + 32#64) ::
        (List.replicate (trace.length - 2) p.stack.base ++ [p.stack.base + 32#64]) ∧
      Rlp.Baseline.SafeTrace call p auth [] trace := by
  let call := Call.encodeSize items data scratch out ioff doff rs payload
  obtain ⟨serial, result, saved, frame, scratchFrame, scratchResult, refusedFrame, parts⟩ := encode_size_serial valid place entry stackBytes
  obtain ⟨final, actual, related, matched, calls, timing⟩ := serial.runSail entry place rfl keep
  have work : serial.events.length ≤ call.instructionBound := by
    have total := serial.work
    simp only [EncodeSizeSerial.events, List.length_append, List.length_map, List.length_singleton]
    omega
  have regs (r : Crypto.RISCV64.Reg) : final.cpu.reg r = serial.final.reg r := by simp [CPU.reg, related.registers]
  have holdScratch (a : Addr) (within : scratch.Contains a) : p.footprint call a :=
    ⟨scratch, by simp [call, Call.inputs, Call.mutableRegions], within⟩
  have holdOut (a : Addr) (within : out.Contains a) : p.footprint call a :=
    ⟨out, by simp [call, Call.inputs, Call.mutableRegions], within⟩
  obtain ⟨canonical, stackPath, safe⟩ := parts.details entry valid place stackBytes
  refine ⟨final, serial.events, actual, work, ?_, ?_, calls, timing, ?_, ?_, ?_, ?_, ?_,
    canonical, stackPath, safe⟩
  · constructor
    · rw [matched.regs.pc, ← related.pc, serial.exits]
    · intro r kept
      rw [matched.regs.gprs, entry.view.regs.gprs]
      congr 1
      exact (regs r).trans (saved r kept)
  · have actualStatus : target.status final = (serial.final.reg 10#5).toNat := by
      change ((readGpr final.machine 10#5).getD 0).toNat = _
      rw [matched.regs.gprs]
      simp [regs]
    rw [actualStatus]
    apply Call.resultAt_transport valid result
    intro region member addr inside
    have scope : p.footprint call addr :=
      ⟨region, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ member)), inside⟩
    exact read8_of_cell addr (related.memory addr scope)
  · intro addr held noStack noScratch noOut
    exact read8_of_cell addr ((related.memory addr held).symm.trans (frame addr noStack noScratch noOut))

  · intro idle a noStack noScratch noOut
    obtain ⟨other, runIdle, agree, _, _, _⟩ :=
      serial.runSailUnder entry place rfl (P := fun _ => True) (fun _ _ => True.intro)
        (advance := fun _ bytes => bytes) (fun _ _ _ _ => rfl)
    rw [idle] at actual
    have same : final = other := congrArg Prod.fst (Option.some.inj (actual.symm.trans runIdle))
    rw [same]
    exact read8_of_cell a ((agree.memory a True.intro).symm.trans (frame a noStack noScratch noOut))
  · intro i lower upper
    obtain ⟨bounded, bytes⟩ := scratchResult i lower upper
    refine ⟨bounded, ?_⟩
    intro k
    have sized : Sized state.cpu.mem.read8 scratch := valid.1.2.2.2
    have fit : scratchSize rs.size ≤ scratch.bytes := by
      by_contra short
      unfold measureCallCutoff at lower
      rw [if_pos (by omega : scratch.bytes < scratchSize rs.size)] at lower
      omega
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset scratch sized.1
      (8 + 8 * i + k.val) (by unfold scratchSize at fit; have := k.isLt; omega)
    exact (read8_of_cell _ (related.memory _ (holdScratch _ inside)).symm).trans (bytes k)
  · intro a inside notWritten
    exact read8_of_cell a ((related.memory a (holdScratch a inside)).symm.trans
      (scratchFrame a inside notWritten))
  · intro err reason a inside
    exact read8_of_cell a ((related.memory a (holdOut a inside)).symm.trans
      (refusedFrame err reason a inside))

#print axioms encode_size_execution

end Rlp.RISCV64
