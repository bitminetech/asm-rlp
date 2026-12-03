import RlpReference.Layout

namespace Rlp.Layout
open Crypto.Baseline (Region)

/-- The absolute address of a nonempty slice and its containment follow from
the independently granted extent, including at the upper address limit. -/
theorem subregion {r : Region} {start len : Nat} (valid : r.Valid)
    (bound : start + len ≤ r.bytes) (positive : 0 < len) :
    (Region.mk (r.base + BitVec.ofNat 64 start) len).Valid ∧
      (∀ addr, (Region.mk (r.base + BitVec.ofNat 64 start) len).Contains addr → r.Contains addr) := by
  unfold Region.Valid at valid
  have offFits : start < 2 ^ 64 := by omega
  have ptrFits : r.base.toNat + start < 2 ^ 64 := by omega
  have address : (r.base + BitVec.ofNat 64 start).toNat = r.base.toNat + start := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt ptrFits]
  constructor
  · change (r.base + BitVec.ofNat 64 start).toNat + len ≤ 2 ^ 64
    rw [address]
    omega
  · intro a h
    change (r.base + BitVec.ofNat 64 start).toNat ≤ a.toNat ∧
      a.toNat < (r.base + BitVec.ofNat 64 start).toNat + len at h
    unfold Region.Contains
    rw [address] at h
    omega

end Rlp.Layout
