import RlpProofs.X86_64.MeasureInvariant
import RlpProofs.MeasureWrittenRange

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference Crypto.Baseline

theorem writtenSlot_inside {r : Region} {m : Memory} {start stop : Nat}
    (sized : Sized m r) (enough : scratchSize stop ≤ r.bytes)
    {address : Val} (written : writtenSlotRange r.base start stop address) : r.Contains address := by
  obtain ⟨i, _, small, lane, bound, rfl⟩ := written
  unfold scratchSize at enough
  exact code_address sized.1 (by omega)

theorem writtenSlot_header_disjoint {r : Region} {m : Memory} {start stop : Nat}
    (sized : Sized m r) (enough : scratchSize stop ≤ r.bytes)
    {address : Val} (header : (Region.mk r.base 8).Contains address) :
    ¬ writtenSlotRange r.base start stop address := by
  rintro ⟨index, _, before, lane, inside, rfl⟩
  have valid : r.base.toNat + r.bytes ≤ 2 ^ 64 := sized.1
  unfold scratchSize at enough
  have width : 8 + 8 * index + lane < 2 ^ 64 := by omega
  have noWrap : r.base.toNat + (8 + 8 * index + lane) < 2 ^ 64 := by omega
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 (8 + 8 * index + lane)).toNat ∧
    (r.base + BitVec.ofNat 64 (8 + 8 * index + lane)).toNat < r.base.toNat + 8 at header
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt noWrap] at header
  omega

end Rlp.X86_64
