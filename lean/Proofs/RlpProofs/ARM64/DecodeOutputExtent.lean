import RlpProofs.ARM64.DecodeTableAccess
import RlpProofs.ARM64.DecodeWriteExtent
import RlpProofs.Region

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def decodeOutputRegion (items : Region) : Result (Array Record) → Region
  | .ok rows => ⟨items.base+8,16+32*rows.size⟩
  | .error _ => ⟨items.base+24,32*recordsThatFit items.bytes⟩

private theorem byte_in_slice {items : Region} {start len off n : Nat} {addr : Addr}
    (valid : items.Valid) (fits : start+len ≤ items.bytes) (lower : start ≤ off)
    (upper : off+n ≤ start+len) (byte : DecodeByte items.base off n addr) :
    items.Contains addr ∧ (Region.mk (items.base+BitVec.ofNat 64 start) len).Contains addr := by
  obtain ⟨lane,small,rfl⟩ := byte
  obtain ⟨slice,inside⟩ := subregion valid fits (by omega : 0 < len)
  have inSlice := caller_region_contains_offset _ slice (off+lane-start) (by change off+lane-start < len; omega)
  change (Region.mk _ len).Contains ((items.base+BitVec.ofNat 64 start)+BitVec.ofNat 64 (off+lane-start)) at inSlice
  rw [BitVec.add_assoc,←BitVec.ofNat_add,show start+(off+lane-start) = off+lane by omega] at inSlice
  exact ⟨inside _ inSlice,inSlice⟩

private theorem row_in_result {items : Region} {input : ByteArray} {i : Nat} {x : Addr}
    (valid : items.Valid) (index : i < decodeExtent (recordsThatFit items.bytes) (rlp_decode input items.bytes))
    (byte : DecodeByte items.base (slotOffset i) 32 x) :
    items.Contains x ∧ (decodeOutputRegion items (rlp_decode input items.bytes)).Contains x := by
  cases outcome : rlp_decode input items.bytes with
  | error status =>
    rw [outcome] at index
    change i < recordsThatFit items.bytes at index
    have fits := positive_slots_fit (by omega : 0 < i+1) index
    have capFits := positive_slots_fit (by omega : 0 < recordsThatFit items.bytes) (Nat.le_refl _)
    exact byte_in_slice (start := 24) (len := 32*recordsThatFit items.bytes) valid capFits
      (by unfold slotOffset; omega) (by unfold slotOffset; omega) byte
  | ok rows =>
    rw [outcome] at index
    change i < rows.size at index
    have fits := decode_records_fit outcome
    exact byte_in_slice (start := 8) (len := 16+32*rows.size) valid (by omega)
      (by unfold slotOffset; omega) (by unfold slotOffset; omega) byte

theorem decode_write_permitted {items : Region} {input : ByteArray} {op : DecodeWrite} {addr : Addr}
    (valid : items.Valid) (extent : op.inExtent (recordsThatFit items.bytes) (rlp_decode input items.bytes))
    (touches : op.touches items.base addr) :
    items.Contains addr ∧ (decodeOutputRegion items (rlp_decode input items.bytes)).Contains addr := by
  cases op with
  | record i row => exact row_in_result valid extent touches
  | close i count =>
    exact row_in_result valid extent ((show DecodeByte items.base (slotOffset i+24) 8 addr from touches).slice (by decide))
  | publish count =>
    obtain ⟨rows,ok,_⟩ := extent
    rw [ok]
    have fits := decode_records_fit ok
    exact byte_in_slice (start := 8) (len := 16+32*rows.size) valid (by omega)
      (Nat.le_refl _) (by omega) (show DecodeByte items.base 8 16 addr from touches)

end Rlp.ARM64
