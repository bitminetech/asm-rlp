import RlpProofs.RISCV64.EncodeScratchHistory
import RlpProofs.RISCV64.EncodeSelectScope
import RlpProofs.RISCV64.EncodeMutableOperands

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region Memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

/-- After a successful measure, exactly the fixed-size record-length slots
supply already-written scratch bytes to the forward traversal. -/
def encodeKnownScratch : Call → Addr → Prop
  | .encode _ _ scratch _ _ _ records _ => writtenSlotRange scratch.base 0 records.size
  | _ => fun _ => False

private theorem encoding_subregion {region : Region} {off count : Nat}
    (valid : region.Valid) (capacity : off + count ≤ region.bytes) (positive : 0 < count) :
    (Region.mk (region.base + BitVec.ofNat 64 off) count).Valid := by
  have room : region.base.toNat + region.bytes ≤ 2^64 := valid
  change (region.base + BitVec.ofNat 64 off).toNat + count ≤ 2^64
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + off < 2^64 by omega)]
  omega

theorem encode_record_input_bytes {m : Memory} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (table : ItemsAt m items io rs) {i slot lane : Nat} (inside : i < rs.size)
    (part : slot + 8 ≤ 32) (inWord : lane < 8) :
    (Call.encode items data scratch out io bo rs bytes).inputReadable
      (((items.base + BitVec.ofNat 64 io) + BitVec.ofNat 64 (32 * i + slot)) + BitVec.ofNat 64 lane) := by
  let records := Region.mk (items.base + BitVec.ofNat 64 io) (32 * rs.size)
  have valid : records.Valid := encoding_subregion table.1.1.1 table.1.2.2.2.1 (by omega)
  apply Or.inl
  apply Or.inr
  rw [BitVec.add_assoc (items.base + BitVec.ofNat 64 io),← BitVec.ofNat_add]
  exact caller_region_contains_offset records valid _ (by change 32 * i + slot + lane < 32 * rs.size; omega)

theorem encode_payload_input_byte {m : Memory} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (content : ByteListAt m data bo bytes) {i : Nat} (within : i < bytes.size) :
    (Call.encode items data scratch out io bo rs bytes).inputReadable
      ((data.base + BitVec.ofNat 64 bo) + BitVec.ofNat 64 i) := by
  let payload := Region.mk (data.base + BitVec.ofNat 64 bo) (1 * bytes.size)
  have valid : payload.Valid := encoding_subregion content.1.1.1 content.1.2.2.2.1 (by omega)
  apply Or.inr
  apply Or.inr
  exact caller_region_contains_offset payload valid _ (by change i < 1 * bytes.size; omega)

theorem encode_record_scratch_byte {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    {i lane : Nat} (within : i < rs.size) (aligned : lane < 8) :
    encodeKnownScratch (.encode items data scratch out io bo rs bytes)
      (scratch.base + BitVec.ofNat 64 (8 + 8 * i) + BitVec.ofNat 64 lane) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨i,Nat.zero_le _,within,lane,aligned,rfl⟩

#print axioms encode_record_input_bytes
#print axioms encode_payload_input_byte
#print axioms encode_record_scratch_byte

end Rlp.RISCV64
