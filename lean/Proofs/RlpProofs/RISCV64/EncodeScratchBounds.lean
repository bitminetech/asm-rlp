import RlpProofs.RISCV64.MeasureScratchHeader
import RlpProofs.RISCV64.MeasureEventModel

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

theorem sized_header_inside {scratch : Region} {m : Crypto.Baseline.Memory}
    (sized : Sized m scratch) {addr : Addr} (inside : (Region.mk scratch.base 8).Contains addr) :
    scratch.Contains addr := by
  have len := sized.2.2.1
  change scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + 8 at inside
  change scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + scratch.bytes
  omega

theorem encode_scratch_header_unwritten {scratch : Region} {m : Crypto.Baseline.Memory}
    {rs : Array Record} {data : ByteArray} (sized : Sized m scratch) {addr : Addr}
    (inside : (Region.mk scratch.base 8).Contains addr) :
    ¬ writtenSlotRange scratch.base (measureCallCutoff rs data scratch.bytes) rs.size addr := by
  rintro ⟨i, low, high, lane, small, here⟩
  by_cases short : scratch.bytes < scratchSize rs.size
  · rw [measureCallCutoff, if_pos short] at low
    omega
  have fits := Nat.le_of_not_gt short
  have valid := sized.1
  have offsetSmall : 8 + 8 * i + lane < 2 ^ 64 := by
    unfold Region.Valid at valid
    unfold scratchSize at fits
    omega
  have noWrap : scratch.base.toNat + (8 + 8 * i + lane) < 2 ^ 64 := by
    unfold Region.Valid at valid
    unfold scratchSize at fits
    omega
  change scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + 8 at inside
  rw [here, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetSmall, Nat.mod_eq_of_lt noWrap] at inside
  omega

end Rlp.RISCV64
