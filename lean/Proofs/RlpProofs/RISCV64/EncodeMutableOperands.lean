import RlpProofs.RISCV64.ScopedControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Width Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Layout (Call)
open Rlp.Baseline (Placement)

private theorem lane_contained {buffer : Region} (valid : buffer.Valid) {off : Nat}
    {width : Width} (within : off + width.bytes ≤ buffer.bytes) (lane : Nat) (byte : lane < width.bytes) :
    buffer.Contains (buffer.base + BitVec.ofNat 64 off + BitVec.ofNat 64 lane) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset buffer valid _ (by omega)

theorem encoder_mutable_read {c : Call} {p : Placement} {buffer : Region} {off : Nat} {width : Width}
    (member : buffer ∈ c.mutableRegions) (valid : buffer.Valid)
    (within : off + width.bytes ≤ buffer.bytes)
    (aligned : (buffer.base + BitVec.ofNat 64 off).toNat % width.bytes = 0) :
    AccessAuthorized c p (.read (buffer.base + BitVec.ofNat 64 off) width) := by
  refine ⟨aligned, fun lane byte => ?_⟩
  have inside := lane_contained valid within lane byte
  exact ⟨⟨buffer, List.mem_append_right _ member, inside⟩,
    Or.inr (Or.inr (Or.inr ⟨buffer, member, inside⟩))⟩

theorem encoder_mutable_write {c : Call} {p : Placement} {buffer : Region} {off : Nat} {width : Width}
    (member : buffer ∈ c.mutableRegions) (valid : buffer.Valid)
    (within : off + width.bytes ≤ buffer.bytes)
    (aligned : (buffer.base + BitVec.ofNat 64 off).toNat % width.bytes = 0) :
    AccessAuthorized c p (.write (buffer.base + BitVec.ofNat 64 off) width) :=
  ⟨aligned,fun lane byte => Or.inr ⟨buffer, member, lane_contained valid within lane byte⟩⟩

theorem encoder_buffer_word_alignment {buffer : Region} (valid : buffer.Valid)
    {off : Nat} (within : off + 8 ≤ buffer.bytes)
    (baseAligned : buffer.base.toNat % 8 = 0) (offsetAligned : off % 8 = 0) :
    (buffer.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have bound : buffer.base.toNat + buffer.bytes ≤ 2^64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : buffer.base.toNat + off < 2^64)]
  omega

#print axioms encoder_mutable_read
#print axioms encoder_mutable_write
#print axioms encoder_buffer_word_alignment

end Rlp.RISCV64
