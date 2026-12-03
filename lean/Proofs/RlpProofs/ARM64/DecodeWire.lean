import RlpProofs.Region
import RlpProofs.ARM64.DecodeEntry

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout Rlp.Baseline
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported

/-- Each wire byte is protected and readable in the caller-provided extent.
The logical address starts at the ByteList offset, including header padding. -/
theorem decode_wire_of_entry {encoded items : Region} {off : Nat} {bytes : ByteArray}
    {p : Placement} {auth : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s) :
    let source := encoded.base + BitVec.ofNat 64 off
    BytesAt s.mem.read8 source 0 bytes ∧
      ∀ i, i < bytes.size →
        p.footprint (.decode encoded items off bytes) (source+BitVec.ofNat 64 i) ∧
        s.mem.canRead (source+BitVec.ofNat 64 i) 1 = true ∧
        (Call.decode encoded items off bytes).inputReadable (source+BitVec.ofNat 64 i) := by
  obtain ⟨_,⟨⟨part,values⟩,_⟩,place,_,native⟩ := entry
  obtain ⟨size,_,_,fits,_,_⟩ := part
  constructor
  · intro i
    have atByte := values i
    rw [Nat.zero_add, BitVec.add_assoc,← BitVec.ofNat_add]
    exact atByte
  · intro i hi
    obtain ⟨valid,within⟩ := subregion size.1 fits (by omega : 0 < 1*bytes.size)
    have inside := caller_region_contains_offset _ valid i (by change i < 1*bytes.size; omega)
    have publicRead : (Call.decode encoded items off bytes).inputReadable
        ((encoded.base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := .inr inside
    exact ⟨⟨encoded,by simp [Call.inputs],within _ inside⟩,
      native.readable _ (place.2.2.2.2.2.2.2.1 _ (.inl publicRead)),publicRead⟩

end Rlp.ARM64
