import RlpProofs.Region
import RlpProofs.Baseline

namespace Rlp.Baseline
open Rlp.Layout
open Crypto.Baseline (Region Memory Address)

private theorem header_inside {r : Region} {n : Nat} {a : Address} (fits : n ≤ r.bytes)
    (inHeader : (Region.mk r.base n).Contains a) : r.Contains a := by
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat+n at inHeader
  unfold Region.Contains
  omega

private theorem part_inside {m : Memory} {r : Region} {off count stride : Nat} {a : Address}
    (part : Part m r off count stride)
    (read : (Region.mk r.base 24).Contains a ∨
      (Region.mk (r.base+BitVec.ofNat 64 off) (stride*count)).Contains a) : r.Contains a := by
  obtain ⟨sized,lower,_,fits,_,_⟩ := part
  rcases read with header | payload
  · exact header_inside (by omega) header
  · by_cases empty : stride*count = 0
    · change _ ≤ a.toNat ∧ a.toNat < _ + (stride*count) at payload
      rw [empty,Nat.add_zero] at payload
      omega
    · exact (subregion sized.1 fits (by omega)).2 a payload

/-- Every permitted read from a declared ABI input or size header is protected
from concurrent replacement for the lifetime of the call. -/
theorem Placement.readable_footprint (p : Placement) {c : Call} {m : Memory} (valid : c.valid m)
    {a : Address} (read : c.inputReadable a ∨ c.headerReadable a) : p.footprint c a := by
  cases c with
  | decode encoded items off bytes =>
    rcases read with wire | size
    · exact ⟨encoded,by simp [Call.inputs],part_inside valid.1.1 wire⟩
    · exact ⟨items,by simp [Call.mutableRegions],header_inside valid.2.2.2.1 size⟩
  | measure i d s x y rs bytes =>
    rcases read with (idx | wire) | hdr
    · exact ⟨i,by simp [Call.inputs],part_inside valid.1.1 idx⟩
    · exact ⟨d,by simp [Call.inputs],part_inside valid.2.1.1 wire⟩
    · exact ⟨s,by simp [Call.mutableRegions],header_inside valid.2.2.2.2.2.1 hdr⟩
  | encodeSize i d s output x y rs bytes =>
    rcases read with (idx | wire) | hdr
    · exact ⟨i,by simp [Call.inputs],part_inside valid.1.1.1 idx⟩
    · exact ⟨d,by simp [Call.inputs],part_inside valid.1.2.1.1 wire⟩
    · exact ⟨s,by simp [Call.mutableRegions],header_inside valid.1.2.2.2.2.2.1 hdr⟩
  | encode i d s output x y rs bytes =>
    rcases read with (idx | wire) | (scratch | out)
    · exact ⟨i,by simp [Call.inputs],part_inside valid.1.1.1 idx⟩
    · exact ⟨d,by simp [Call.inputs],part_inside valid.1.2.1.1 wire⟩
    · exact ⟨s,by simp [Call.mutableRegions],header_inside valid.1.2.2.2.2.2.1 scratch⟩
    · exact ⟨output,by simp [Call.mutableRegions],header_inside valid.2.2.2.1 out⟩

end Rlp.Baseline
