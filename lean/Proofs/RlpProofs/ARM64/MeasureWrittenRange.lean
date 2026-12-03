import RlpProofs.ARM64.MeasureIteration
import RlpProofs.MeasureWrittenRange

namespace Rlp.ARM64

open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)
open Crypto.Baseline (Region)

structure MeasurePublicWriteEffects (P : Addr → Prop) (scratch : Region)
    (records : Array Record) (bytes : ByteArray) (before after : Arm64.State)
    (trace : List Event) : Prop where
  exactSlots : ∀ addr, addr ∈ trace.flatMap (·.writes) ↔
    writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size addr
  unchanged : ∀ addr, P addr → addr ∉ trace.flatMap (·.writes) →
    after.mem.read8 addr = before.mem.read8 addr
  value : ∀ addr ∈ trace.flatMap (·.writes), ∃ i : Fin records.size, ∃ lane : Fin 8,
    addr = scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane.val) ∧
      after.mem.read8 addr = BitVec.ofNat 8 (subtreeLength records bytes i.val / 256 ^ lane.val)


end Rlp.ARM64
