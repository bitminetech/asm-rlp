import RlpProofs.RISCV64.DecodeBody
import RlpProofs.ARM64.DecodeOutputExtent

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference
open Rlp.ARM64 (DecodeWrite DecodeByte applyDecodeWrites putWord)

theorem decode_put_disjoint (m : Arm64.Memory) (base addr : Addr) (off value : Nat)
    (apart : ¬DecodeByte base off 8 addr) : (putWord m base off value).read8 addr = m.read8 addr := by
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro lane hit
  apply apart
  exact ⟨lane.val,lane.isLt,by rw [hit,BitVec.add_assoc,←BitVec.ofNat_add]⟩

theorem decode_edit_disjoint (m : Arm64.Memory) (base addr : Addr) (op : DecodeWrite)
    (apart : ¬op.touches base addr) : (op.apply base m).read8 addr = m.read8 addr := by
  cases op with
  | close i n => exact decode_put_disjoint _ _ _ _ _ apart
  | publish n =>
    have word (off : Nat) (small : off = 8 ∨ off = 16) : ¬DecodeByte base off 8 addr := by
      rintro ⟨lane,fit,eq⟩
      apply apart
      rcases small with rfl|rfl
      · exact ⟨lane,by omega,eq⟩
      · exact ⟨8+lane,by omega,by rwa [show 8+(8+lane) = 16+lane by omega]⟩
    exact (decode_put_disjoint _ _ _ _ _ (word 16 (.inr rfl))).trans (decode_put_disjoint _ _ _ _ _ (word 8 (.inl rfl)))
  | record i r =>
    have word (d : Nat) (inside : d+8 ≤ 32) : ¬DecodeByte base (slotOffset i+d) 8 addr := fun hit =>
      apart (ARM64.DecodeByte.slice inside hit)
    simp only [DecodeWrite.apply,ARM64.storeRecord,decode_put_disjoint _ _ _ _ _ (word 24 (by decide)),
      decode_put_disjoint _ _ _ _ _ (word 16 (by decide)),decode_put_disjoint _ _ _ _ _ (word 8 (by decide))]
    exact decode_put_disjoint _ _ _ _ _ (by simpa using word 0 (by decide))

theorem decode_writes_disjoint (m : Arm64.Memory) (base addr : Addr) (writes : List DecodeWrite)
    (apart : ∀ op ∈ writes, ¬op.touches base addr) : (applyDecodeWrites base m writes).read8 addr = m.read8 addr := by
  induction writes generalizing m with
  | nil => rfl
  | cons op tail ih =>
    exact (ih _ (fun q member => apart q (List.mem_cons_of_mem _ member))).trans (decode_edit_disjoint _ _ _ _ (apart _ List.mem_cons_self))

theorem decode_store_extent (input : ByteArray) (items : Region) {op : DecodeWrite} (member : op ∈ decodeBodyWrites input items) :
    op.inExtent (recordsThatFit items.bytes) (rlp_decode input items.bytes) := by
  by_cases empty : input.size = 0
  · simp [decodeBodyWrites,empty] at member
  · simp only [decodeBodyWrites,if_neg empty] at member
    rw [rlp_decode,if_neg empty]
    exact (ARM64.scan_write_extent input (recordsThatFit items.bytes) 0 input.size (Nat.le_refl _) [] #[]
      (Nat.zero_le _) (by simp)).2 op member

theorem decode_serial_outside (m : Arm64.Memory) {addr : Addr} (input : ByteArray) {items : Region}
    (valid : items.Valid) (apart : ¬items.Contains addr) :
    (applyDecodeWrites items.base m (decodeBodyWrites input items)).read8 addr = m.read8 addr :=
  decode_writes_disjoint _ _ _ _ fun op member hit => apart (ARM64.decode_write_permitted valid (decode_store_extent input items member) hit).1

theorem decode_serial_size_word (m : Arm64.Memory) {addr : Addr} (input : ByteArray) {items : Region}
    (size : Sized m.read8 items) (header : (Region.mk items.base 8).Contains addr) :
    (applyDecodeWrites items.base m (decodeBodyWrites input items)).read8 addr = m.read8 addr := by
  apply decode_writes_disjoint
  intro op member hit
  obtain ⟨_,byte⟩ := ARM64.decode_write_permitted size.1 (decode_store_extent input items member) hit
  have valid := size.1
  have enough := size.2.2.1
  unfold Region.Valid at valid
  cases result : rlp_decode input items.bytes with
  | ok rows =>
    rw [result] at byte
    have fit := decode_records_fit result
    change items.base.toNat ≤ addr.toNat ∧ addr.toNat < items.base.toNat+8 at header
    change (items.base+8#64).toNat ≤ addr.toNat ∧ _ at byte
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by change items.base.toNat+8 < 2^64; omega)] at byte
    change items.base.toNat+8 ≤ addr.toNat ∧ _ at byte
    omega
  | error err =>
    rw [result] at byte
    change items.base.toNat ≤ addr.toNat ∧ addr.toNat < items.base.toNat+8 at header
    change (items.base+24#64).toNat ≤ addr.toNat ∧ addr.toNat < (items.base+24#64).toNat+32*recordsThatFit items.bytes at byte
    have room : 0 < recordsThatFit items.bytes := by omega
    have fit := positive_slots_fit room (Nat.le_refl _)
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by change items.base.toNat+24 < 2^64; omega)] at byte
    change items.base.toNat+24 ≤ addr.toNat ∧ _ at byte
    omega

end Rlp.RISCV64
