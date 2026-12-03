import RlpProofs.RISCV64.MeasureOperands
import RlpProofs.RISCV64.MeasureListControl
import RlpProofs.RISCV64.MeasureControl
import RlpProofs.RISCV64.MeasureSelect

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

private theorem part_bounds {m : Crypto.Baseline.Memory} {r : Region} {off count stride : Nat}
    (part : Part m r off count stride) :
    let elements := Region.mk (r.base + BitVec.ofNat 64 off) (stride * count)
    elements.Valid ∧ elements.base.toNat % 8 = 0 ∧ ∀ a, elements.Contains a → r.Contains a := by
  let elements := Region.mk (r.base + BitVec.ofNat 64 off) (stride * count)
  have bounded := part.2.2.2.1
  have alignBase := part.1.2.1
  have alignOff := part.2.2.1
  have valid := part.1.1
  unfold Region.Valid at valid
  have baseSmall := r.base.isLt
  have exactBase : elements.base.toNat = r.base.toNat + off ∨ elements.bytes = 0 := by
    by_cases empty : stride * count = 0
    · exact Or.inr empty
    · left
      change (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
        Nat.mod_eq_of_lt (by omega : r.base.toNat + off < 2^64)]
  have addr : elements.base = r.base + BitVec.ofNat 64 off := rfl
  have alignElements : elements.base.toNat % 8 = 0 := by
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, alignElements, ?_⟩
  · rcases exactBase with h | none
    · unfold Region.Valid
      rw [h]
      change r.base.toNat + off + stride * count ≤ 2^64
      omega
    · unfold Region.Valid
      rw [none, Nat.add_zero]
      exact Nat.le_of_lt elements.base.isLt
  · intro a within
    unfold Region.Contains at within ⊢
    rcases exactBase with h | none
    · rw [h] at within
      change _ ∧ a.toNat < r.base.toNat + off + stride * count at within
      omega
    · rw [none] at within
      omega

theorem record_read_operand {p : Rlp.Baseline.Placement} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) {i slot : Nat} (index : i < rs.size)
    (inside : slot + 8 ≤ 32) (aligned : slot % 8 = 0) :
    AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p
      (.read ((items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i + slot)) .double) := by
  let records := Region.mk (items.base + BitVec.ofNat 64 itemsOff) (32 * rs.size)
  obtain ⟨segment, alignedBase, subset⟩ := part_bounds table.1
  have baseEven : records.base.toNat % 8 = 0 := alignedBase
  have regionBound : records.base.toNat + 32 * rs.size ≤ 2^64 := segment
  have fit : 32 * i + slot < 32 * rs.size := by omega
  have offsetFits : 32 * i + slot < 2^64 := by omega
  have addrFits : records.base.toNat + (32 * i + slot) < 2^64 := by omega
  refine ⟨?_, ?_⟩
  · change (records.base + BitVec.ofNat 64 (32 * i + slot)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits, Nat.mod_eq_of_lt addrFits]
    omega
  · intro j hj
    change j < 8 at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have contained := caller_region_contains_offset records segment (32 * i + slot + j) (by change 32 * i + slot + j < 32 * rs.size; omega)
    refine ⟨⟨items, by simp [Call.inputs], subset _ contained⟩, Or.inl ?_⟩
    exact Or.inl (Or.inr contained)

theorem measure_list_setup_operands (s : CPU) {p : Rlp.Baseline.Placement} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff i : Nat} {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) (index : i < rs.size)
    (point : s.reg 17#5 = (items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i)) :
    ∀ row ∈ positionRows s measureListSetup, ∀ a ∈ row.2.accesses row.1,
      AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p a := by
  intro row seen a hit
  simp only [positionRows, measureListSetup, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at hit
  all_goals try (subst a; exact True.intro)
  rcases hit with rfl | rfl
  · exact True.intro
  · rw [point, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact record_read_operand table index (slot := 24) (by decide) (by decide)

#print axioms record_read_operand
#print axioms measure_list_setup_operands


theorem measure_payload_operand {p : Rlp.Baseline.Placement} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff offset : Nat} {rs : Array Record} {data : ByteArray}
    (payload : ByteListAt memory dataRegion dataOff data) (index : offset < data.size) :
    AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p
      (.read ((dataRegion.base + BitVec.ofNat 64 dataOff) + BitVec.ofNat 64 offset) .byte) := by
  let buf := Region.mk (dataRegion.base + BitVec.ofNat 64 dataOff) (1 * data.size)
  obtain ⟨segment, _, subset⟩ := part_bounds payload.1
  refine ⟨by exact Nat.mod_one _, ?_⟩
  intro j inByte
  have zero : j = 0 := by change j < 1 at inByte; omega
  rw [zero]
  simp only [BitVec.add_zero]
  have contained := caller_region_contains_offset buf segment offset (by simpa [buf] using index)
  refine ⟨⟨dataRegion, by simp [Call.inputs], subset _ contained⟩, Or.inl ?_⟩
  exact Or.inr (Or.inr contained)

theorem measure_single_leaf_operands (s : CPU) {p : Rlp.Baseline.Placement} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff i offset : Nat}
    {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) (payload : ByteListAt memory dataRegion dataOff data)
    (inside : i < rs.size) (offsetInside : offset < data.size)
    (point : s.reg 17#5 = (items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i))
    (dataBase : s.reg 15#5 = dataRegion.base + BitVec.ofNat 64 dataOff)
    (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 1)
    (offWord : WordAt s.mem.read8 (s.reg 17#5) 8 offset) :
    ∀ row ∈ positionRows s measureLowLeaf, ∀ a ∈ row.2.accesses row.1,
      AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p a := by
  have atLen := read_word_at lenWord
  have atOff := read_word_at offWord
  intro row seen a hit
  simp only [positionRows, measureLowLeaf, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at hit
  all_goals try (subst a; exact True.intro)
  · rcases hit with rfl | rfl
    · exact True.intro
    · rw [point, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact record_read_operand table inside (slot := 16) (by decide) (by decide)
  · rcases hit with rfl | rfl
    · exact True.intro
    · simp [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
        Crypto.RISCV64.Width.load, one, atLen]
      rw [point, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact record_read_operand table inside (slot := 8) (by decide) (by decide)
  · rcases hit with rfl | rfl
    · exact True.intro
    · simp [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
        Crypto.RISCV64.Width.load, one, atLen, atOff, dataBase]
      rw [BitVec.add_comm (BitVec.ofNat 64 offset)]
      exact measure_payload_operand payload offsetInside

#print axioms measure_single_leaf_operands


end Rlp.RISCV64
