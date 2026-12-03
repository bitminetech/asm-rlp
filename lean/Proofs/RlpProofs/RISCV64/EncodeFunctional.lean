import RlpProofs.RISCV64.EncodeSerial
import RlpProofs.LayoutTransport

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Region Memory Preserves)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The linked encoder completes its nested measurement and its final
return on Sail under every environment preserving the declared caller loans. -/
theorem encode_functional {p : Placement} {auth : Authority} {state : State}
    {items data scratch out : Region} {ioff doff : Nat} {rs : Array Record} {payload : ByteArray}
    (valid : (Call.encode items data scratch out ioff doff rs payload).valid state.cpu.mem.read8)
    (place : p.valid (.encode items data scratch out ioff doff rs payload) auth)
    (entry : Entry (.encode items data scratch out ioff doff rs payload) p auth state)
    (stackBytes : p.stack.bytes = 48) {advance : Nat → Memory → Memory}
    (keep : Preserves (p.footprint (.encode items data scratch out ioff doff rs payload)) advance) :
    let call := Call.encode items data scratch out ioff doff rs payload
    ∃ final trace, target.run p auth advance call.instructionBound state = some (final, trace) ∧
      trace.length ≤ call.instructionBound ∧ target.returned p state final ∧
      call.resultAt (target.memory final) (target.status final) ∧
      target.callsAndEffects .encode state trace ∧ target.timing state trace ∧
      (∀ a, p.footprint call a → ¬p.stack.Contains a → ¬scratch.Contains a → ¬out.Contains a →
        final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      (advance = (fun _ bytes => bytes) →
        ∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬out.Contains a →
        final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      MeasuredSuffix final.cpu scratch.base rs payload (measureCallCutoff rs payload scratch.bytes) ∧
      (∀ a, scratch.Contains a →
        ¬writtenSlotRange scratch.base (measureCallCutoff rs payload scratch.bytes) rs.size a →
        final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      (∀ err, rlp_encode rs payload scratch.bytes out.bytes = .error err →
        ∀ a, out.Contains a → final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      (∀ output, rlp_encode rs payload scratch.bytes out.bytes = .ok output →
        ∀ a, out.Contains a → (∀ j < 16, a ≠ out.base + BitVec.ofNat 64 (8 + j)) →
          (∀ j < output.size, a ≠ out.base + 24#64 + BitVec.ofNat 64 j) →
          final.cpu.mem.read8 a = state.cpu.mem.read8 a) ∧
      (∃ serial : EncodeSerial p call state.cpu, trace = serial.events) := by
  let call := Call.encode items data scratch out ioff doff rs payload
  obtain ⟨serial, _, result, saved, frame, scratchFrame, scratchResult, refusedFrame, preciseFrame⟩ := encode_serial valid place entry stackBytes
  obtain ⟨final, actual, related, matched, calls, timing⟩ := serial.runSail entry place rfl keep
  have work : serial.events.length ≤ call.instructionBound := by
    change serial.events.length ≤ (Call.encode items data scratch out ioff doff rs payload).instructionBound
    have total := serial.work
    simp only [EncodeSerial.events, List.length_append, List.length_map, List.length_singleton]
    omega
  have regs (r : Crypto.RISCV64.Reg) : final.cpu.reg r = serial.final.reg r := by simp [CPU.reg, related.registers]
  have holdScratch (a : Addr) (within : scratch.Contains a) : p.footprint call a :=
    ⟨scratch, by simp [call, Call.inputs, Call.mutableRegions], within⟩
  have holdOut (a : Addr) (within : out.Contains a) : p.footprint call a :=
    ⟨out, by simp [call, Call.inputs, Call.mutableRegions], within⟩
  refine ⟨final, serial.events, actual, work, ?_, ?_, calls, timing, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨serial, rfl⟩⟩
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
  · intro payload success a inside noMetadata noPayload
    exact read8_of_cell a ((related.memory a (holdOut a inside)).symm.trans
      (preciseFrame payload success a inside noMetadata noPayload))

#print axioms encode_functional

end Rlp.RISCV64
