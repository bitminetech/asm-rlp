import RlpProofs.RISCV64.DecodeBody
import RlpProofs.RISCV64.DecodeEntrySites
import RlpProofs.RISCV64.DecodeScanTrace

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region Authority Memory)
open Rlp.Baseline (Placement Event SafeTrace)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def decodeBodyTrace (base : Addr) (encoded items : Region) (off : Nat) (input : ByteArray) : List Event :=
  if input.size = 0 then
    (DecodeSetupBlock.input.eventSites encoded.base items.base).map (MeasureEventSite.atBase (Routine.decode.address base))
  else
    setupTrace base encoded.base items.base items.bytes ++
      scanTrace base (encoded.base+BitVec.ofNat 64 off) items.base input (recordsThatFit items.bytes) 0 input.size (Nat.le_refl _) [] 0 true

def decodeResultExit : Status → DecodeExit
  | .ok => .ok | .empty => .empty | .bufferTooSmall => .short | .truncated => .truncated
  | .trailingBytes => .trailing | .negativeLength => .negative | .nonCanonical => .nonCanonical
  | .lengthOverflow => .short

def decodeActualExit (input : ByteArray) (bytes : Nat) : DecodeExit :=
  match rlp_decode input bytes with
  | .ok _ => .ok
  | .error err => decodeResultExit err

def decodeExitTrace (base : Addr) (e : DecodeExit) :=
  (bareSites [e.offset,e.offset+2]).map (MeasureEventSite.atBase (Routine.decode.address base))

def decodePublicEvents (base : Addr) (encoded items : Region) (off : Nat) (input : ByteArray) :=
  decodeBodyTrace base encoded items off input ++ decodeExitTrace base (decodeActualExit input items.bytes)

structure DecodeRun (encoded items : Region) (off : Nat) (input : ByteArray) (p : Placement) (auth : Authority)
    (advance : Nat → Memory → Memory) (state final : State) (trace : List Event) : Prop where
  actual : target.run p auth advance (Call.decode encoded items off input).instructionBound state = some (final,trace)
  returned : target.returned p state final
  result : (Call.decode encoded items off input).resultAt (target.memory final) (target.status final)
  budget : trace.length ≤ (Call.decode encoded items off input).instructionBound
  safe : SafeTrace (.decode encoded items off input) p auth [] trace
  effects : target.callsAndEffects .decode state trace
  timing : target.timing state trace
  stack : ∀ e ∈ trace, e.sp = state.cpu.reg 2#5
  shape : trace.map stripEvent = decodePublicEvents p.code.base encoded items off input
  memory : ∀ addr, p.footprint (.decode encoded items off input) addr →
    final.cpu.mem.read8 addr = (ARM64.applyDecodeWrites items.base state.cpu.mem (decodeBodyWrites input items)).read8 addr
  idle : advance = (fun _ m => m) →
    final.cpu.mem = ARM64.applyDecodeWrites items.base state.cpu.mem (decodeBodyWrites input items)

end Rlp.RISCV64
