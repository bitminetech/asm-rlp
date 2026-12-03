import RlpProofs.RISCV64.EncodeSizeNative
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
        final.cpu.mem.read8 a = state.cpu.mem.read8 a) := by
  let call := Call.encodeSize items data scratch out ioff doff rs payload
  obtain ⟨serial, result, saved, frame⟩ := encode_size_serial valid place entry stackBytes
  obtain ⟨final, actual, related, matched, calls, timing⟩ := serial.runSail entry place rfl keep
  have work : serial.events.length ≤ call.instructionBound := by
    have total := serial.work
    simp only [EncodeSizeSerial.events, List.length_append, List.length_map, List.length_singleton]
    omega
  have regs (r : Crypto.RISCV64.Reg) : final.cpu.reg r = serial.final.reg r := by simp [CPU.reg, related.registers]
  refine ⟨final, serial.events, actual, work, ?_, ?_, calls, timing, ?_⟩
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

#print axioms encode_size_execution

end Rlp.RISCV64
