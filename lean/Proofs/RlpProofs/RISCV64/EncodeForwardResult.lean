import RlpProofs.RISCV64.EncodePieceMemory
import Proofs.ARM64.ImportedCallerEntry

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Rlp.Layout Rlp.Reference

theorem encode_forward_preserves_outside {out : Region} {before after : Memory} {bytes : ByteArray}
    (stores : EncodePieceMemory (out.base + 24#64) before after bytes)
    (valid : out.Valid) (enough : 24 + bytes.size ≤ out.bytes) :
    ∀ a, ¬out.Contains a → after.cells a = before.cells a := by
  intro a outside
  apply stores.preserves
  intro j inside
  have here : out.Contains (out.base + 24#64 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc]
    change out.Contains (out.base + (BitVec.ofNat 64 24 + BitVec.ofNat 64 j))
    rw [← BitVec.ofNat_add]
    exact caller_region_contains_offset out valid _ (by omega)
  exact fun h => outside (h.symm ▸ here)

theorem encode_forward_payload_layout {out : Region} {before after : Memory} {bytes : ByteArray}
    (stores : EncodePieceMemory (out.base + 24#64) before after bytes)
    (header : Part before.read8 out 24 bytes.size 1) :
    ByteListAt after.read8 out 24 bytes := by
  have enough := header.2.2.2.1
  have span : out.base.toNat + out.bytes ≤ 2^64 := header.1.1
  have keep {off value : Nat} (boundary : off + 8 ≤ 24)
      (word : WordAt before.read8 out.base off value) : WordAt after.read8 out.base off value := by
    refine ⟨word.1,fun lane => ?_⟩
    have cell := stores.preserves (out.base + BitVec.ofNat 64 (off + lane.val)) (fun j inside hit => by
      have old := congrArg (fun a => (a - out.base).toNat) hit
      have addr : out.base + 24#64 + BitVec.ofNat 64 j = out.base + BitVec.ofNat 64 (24 + j) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
      rw [addr] at old
      simp only [BitVec.add_comm out.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show off + lane.val < 2^64 by omega),
        Nat.mod_eq_of_lt (show 24 + j < 2^64 by omega)] at old
      omega)
    exact (read8_of_cell _ cell).trans (word.2 lane)
  refine ⟨⟨⟨header.1.1,header.1.2.1,header.1.2.2.1,keep (by decide) header.1.2.2.2⟩,
    header.2.1,header.2.2.1,enough,keep (by decide) header.2.2.2.2.1,
    keep (by decide) header.2.2.2.2.2⟩,?_⟩
  intro lane
  have original := stores.bytesAt lane
  change after.read8 (out.base + BitVec.ofNat 64 (24 + lane.val)) = bytes[lane.val].toBitVec
  rw [BitVec.ofNat_add]
  simpa only [BitVec.add_assoc,Nat.zero_add] using original

#print axioms encode_forward_preserves_outside
#print axioms encode_forward_payload_layout

end Rlp.RISCV64
