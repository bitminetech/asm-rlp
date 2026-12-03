import RlpProofs.RISCV64.DecodeExecution
import RlpProofs.RISCV64.DecodeCheckedTrace

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Region Memory Preserves)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Event Placement SafeTrace)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

/-- For every admissible inter-instruction schedule the real Sail machine
retires this byte-checked path and returns to the original caller. -/
theorem decode_scheduled {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {auth : Authority} {state : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth state)
    {advance : Nat → Memory → Memory} (keep : Preserves (p.footprint (.decode encoded items off input)) advance) :
    ∃ out events, DecodeRun encoded items off input p auth advance state out events :=
  decode_execute entry keep (fun pc value => decode_complete_shape entry pc value)

end Rlp.RISCV64
