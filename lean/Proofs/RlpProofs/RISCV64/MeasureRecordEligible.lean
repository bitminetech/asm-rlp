import RlpProofs.RISCV64.MeasureOperands
import RlpProofs.RISCV64.MeasureEligibleFree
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

theorem record_read_eligible {p : Rlp.Baseline.Placement} {extra : Addr → Prop} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) {i slot : Nat} (index : i < rs.size)
    (inside : slot + 8 ≤ 32) :
    EligibleRead (Call.measure items dataRegion scratch itemsOff dataOff rs data) p extra
      (.read ((items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i + slot)) .double) := by
  let records := Region.mk (items.base + BitVec.ofNat 64 itemsOff) (32 * rs.size)
  obtain ⟨segment, _, _⟩ := part_bounds table.1
  intro j hj
  change j < 8 at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have contained := caller_region_contains_offset records segment (32 * i + slot + j) (by
    change 32 * i + slot + j < 32 * rs.size
    omega)
  exact Or.inl (Or.inl (Or.inr contained))

theorem measure_list_setup_eligible (s : CPU) {p : Rlp.Baseline.Placement} {extra : Addr → Prop} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff i : Nat} {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) (index : i < rs.size)
    (point : s.reg 17#5 = (items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i)) :
    ∀ row ∈ positionRows s measureListSetup, ∀ a ∈ row.2.accesses row.1,
      EligibleRead (Call.measure items dataRegion scratch itemsOff dataOff rs data) p extra a := by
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
    exact record_read_eligible table index (slot := 24) (by decide)

#print axioms record_read_eligible
#print axioms measure_list_setup_eligible


theorem measure_payload_eligible {p : Rlp.Baseline.Placement} {extra : Addr → Prop} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff offset : Nat} {rs : Array Record} {data : ByteArray}
    (payload : ByteListAt memory dataRegion dataOff data) (index : offset < data.size) :
    EligibleRead (Call.measure items dataRegion scratch itemsOff dataOff rs data) p extra
      (.read ((dataRegion.base + BitVec.ofNat 64 dataOff) + BitVec.ofNat 64 offset) .byte) := by
  let buf := Region.mk (dataRegion.base + BitVec.ofNat 64 dataOff) (1 * data.size)
  obtain ⟨segment, _, _⟩ := part_bounds payload.1
  intro j inByte
  have zero : j = 0 := by change j < 1 at inByte; omega
  rw [zero]
  simp only [BitVec.add_zero]
  have contained := caller_region_contains_offset buf segment offset (by simpa [buf] using index)
  exact Or.inl (Or.inr (Or.inr contained))

theorem measure_single_leaf_eligible (s : CPU) {p : Rlp.Baseline.Placement} {extra : Addr → Prop} {memory : Crypto.Baseline.Memory}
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
      EligibleRead (Call.measure items dataRegion scratch itemsOff dataOff rs data) p extra a := by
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
      exact record_read_eligible table inside (slot := 16) (by decide)
  · rcases hit with rfl | rfl
    · exact True.intro
    · simp [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
        Crypto.RISCV64.Width.load, one, atLen]
      rw [point, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact record_read_eligible table inside (slot := 8) (by decide)
  · rcases hit with rfl | rfl
    · exact True.intro
    · simp [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
        Crypto.RISCV64.Width.load, one, atLen, atOff, dataBase]
      rw [BitVec.add_comm (BitVec.ofNat 64 offset)]
      exact measure_payload_eligible payload offsetInside

#print axioms measure_single_leaf_eligible


theorem measure_selector_eligible (s : CPU) {p : Rlp.Baseline.Placement} {extra : Addr → Prop} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff i : Nat} {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) (index : i < rs.size)
    (limit : i + 1 < 2^64)
    (pos : s.reg 14#5 = BitVec.ofNat 64 (i + 1))
    (itemBase : s.reg 13#5 = items.base + BitVec.ofNat 64 itemsOff) :
    ∀ row ∈ positionRows s measureSelect, ∀ a ∈ row.2.accesses row.1,
      EligibleRead (Call.measure items dataRegion scratch itemsOff dataOff rs data) p extra a := by
  have nz : BitVec.ofNat 64 (i + 1) ≠ 0#64 := by
    intro zero
    have number := congrArg BitVec.toNat zero
    change (i + 1) % (2^64) = 0 at number
    rw [Nat.mod_eq_of_lt limit] at number
    omega
  have minus : BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have addr : (BitVec.ofNat 64 i <<< 5) + (items.base + BitVec.ofNat 64 itemsOff) =
      items.base + BitVec.ofNat 64 itemsOff + BitVec.ofNat 64 (32 * i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 32 + (items.base + BitVec.ofNat 64 itemsOff) = _
    rw [BitVec.add_comm _ (items.base + _), ← BitVec.ofNat_mul, Nat.mul_comm i]
  have zero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  intro row member a visited
  simp only [positionRows, measureSelect, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, measureOuterGuard] at visited
  all_goals try (subst a; exact True.intro)
  rcases visited with rfl | rfl
  · exact True.intro
  · simp [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, measureOuterGuard,
      Crypto.RISCV64.Branch.taken, pos, nz, minus, itemBase, addr, zero]
    have grant := record_read_eligible (p := p) (extra := extra) (dataRegion := dataRegion) (scratch := scratch)
      (dataOff := dataOff) (data := data) table index (slot := 0) (by decide)
    simpa only [Nat.add_zero] using grant

#print axioms measure_selector_eligible




end Rlp.RISCV64
