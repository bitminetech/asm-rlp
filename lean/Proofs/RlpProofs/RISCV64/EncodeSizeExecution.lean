import RlpProofs.RISCV64.EncodeSizeFunctional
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
  obtain ⟨final, trace, run, bound, returned, result, effects, timing, fixed, frame, scratchWords,
    scratchFixed, rejected, serial, witness, rfl⟩ := encode_size_functional valid place entry stackBytes keep
  obtain ⟨canonical, stackPath, safe⟩ := witness.details entry valid place stackBytes
  exact ⟨final, serial.events, run, bound, returned, result, effects, timing, fixed, frame, scratchWords,
    scratchFixed, rejected, canonical, stackPath, safe⟩

#print axioms encode_size_execution

end Rlp.RISCV64
