import RlpProofs.RISCV64.EncodeOutputLayout
import RlpProofs.RISCV64.EncodeMeasureScope
import RlpProofs.RISCV64.MeasureOperands

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction Access)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16384
set_option maxHeartbeats 850000

private theorem encode_item_header {p : Placement} {items data scratch out : Region}
    {io bo offset : Nat} {rs : Array Record} {bytes : ByteArray}
    (valid : items.Valid) (aligned : items.base.toNat % 8 = 0) (large : 24 ≤ items.bytes)
    (fits : offset + 8 ≤ 24) (laneAlign : offset % 8 = 0) :
    AccessAuthorized (.encode items data scratch out io bo rs bytes) p
      (.read (items.base + BitVec.ofNat 64 offset) .double) := by
  refine ⟨encoder_buffer_word_alignment valid (by omega) aligned laneAlign, ?_⟩
  intro j inByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  let a := items.base + BitVec.ofNat 64 (offset+j)
  have header : (Region.mk items.base 24).Contains a := by
    have span : (Region.mk items.base 24).Valid := by
      have space : items.base.toNat + items.bytes ≤ 2^64 := valid
      change items.base.toNat + 24 ≤ 2^64
      omega
    exact caller_region_contains_offset _ span _ (by
      change j < 8 at inByte
      change offset+j < 24
      omega)
  have whole := caller_region_contains_offset items valid (offset+j) (by
    change j < 8 at inByte
    omega)
  exact ⟨⟨items,by simp [Call.inputs],whole⟩, Or.inl (Or.inl (Or.inl header))⟩

private theorem encode_data_header {p : Placement} {items data scratch out : Region}
    {io bo offset : Nat} {rs : Array Record} {bytes : ByteArray}
    (valid : data.Valid) (aligned : data.base.toNat % 8 = 0) (large : 24 ≤ data.bytes)
    (fits : offset + 8 ≤ 24) (laneAlign : offset % 8 = 0) :
    AccessAuthorized (.encode items data scratch out io bo rs bytes) p
      (.read (data.base + BitVec.ofNat 64 offset) .double) := by
  refine ⟨encoder_buffer_word_alignment valid (by omega) aligned laneAlign, ?_⟩
  intro j inByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  let a := data.base + BitVec.ofNat 64 (offset+j)
  have header : (Region.mk data.base 24).Contains a := by
    have span : (Region.mk data.base 24).Valid := by
      have space : data.base.toNat + data.bytes ≤ 2^64 := valid
      change data.base.toNat + 24 ≤ 2^64
      omega
    exact caller_region_contains_offset _ span _ (by
      change j < 8 at inByte
      change offset+j < 24
      omega)
  have whole := caller_region_contains_offset data valid (offset+j) (by
    change j < 8 at inByte
    omega)
  exact ⟨⟨data,by simp [Call.inputs],whole⟩, Or.inl (Or.inr (Or.inl header))⟩

theorem encode_prepare_records_operands (s : CPU) {p : Placement} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (left : s.reg 9#5 = items.base) (right : s.reg 18#5 = data.base)
    (itemsAt : ItemsAt s.mem.read8 items io rs) (dataAt : ByteListAt s.mem.read8 data bo bytes) :
    AuthorizedRows (.encode items data scratch out io bo rs bytes) p (positionRows s encodePrepareRecords) := by
  let c := Call.encode items data scratch out io bo rs bytes
  have itemRoom : 24 ≤ items.bytes := by
    have low := itemsAt.1.2.1
    have upper := itemsAt.1.2.2.2.1
    omega
  have dataRoom : 24 ≤ data.bytes := by
    have low := dataAt.1.2.1
    have upper := dataAt.1.2.2.2.1
    omega
  have itemWord (offset : Nat) (fits : offset+8 ≤ 24) (even : offset % 8 = 0) :
      AccessAuthorized c p (.read (items.base + BitVec.ofNat 64 offset) .double) :=
    encode_item_header itemsAt.1.1.1 itemsAt.1.1.2.1 itemRoom fits even
  have dataWord (offset : Nat) (fits : offset+8 ≤ 24) (even : offset % 8 = 0) :
      AccessAuthorized c p (.read (data.base + BitVec.ofNat 64 offset) .double) :=
    encode_data_header dataAt.1.1.1 dataAt.1.1.2.1 dataRoom fits even
  intro row member a used
  simp only [positionRows,encodePrepareRecords,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses] at used
  all_goals try (subst a; exact True.intro)
  all_goals
    rcases used with rfl | rfl
    · exact True.intro
    · simp only [Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,
        if_neg (show 9#5 ≠ 0 by decide), if_neg (show 18#5 ≠ 0 by decide),
        if_neg (show 9#5 ≠ 10#5 by decide), if_neg (show 9#5 ≠ 11#5 by decide),
        if_neg (show 18#5 ≠ 9#5 by decide), if_neg (show 18#5 ≠ 10#5 by decide),
        if_neg (show 18#5 ≠ 11#5 by decide), if_neg (show 18#5 ≠ 6#5 by decide),left,right]
      first | exact itemWord 8 (by decide) (by decide) | exact itemWord 16 (by decide) (by decide) |
        exact dataWord 8 (by decide) (by decide)

#print axioms encode_prepare_records_operands

end Rlp.RISCV64
