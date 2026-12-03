import RlpProofs.RISCV64.DataGrants
import RlpProofs.RISCV64.MeasureLayout
import RlpProofs.RISCV64.MeasureStore

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem aligned_region_offset {region : Region} {off : Nat}
    (valid : region.Valid) (baseAligned : region.base.toNat % 8 = 0)
    (offset : off % 8 = 0) (fits : off < region.bytes) :
    (region.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  unfold Region.Valid at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + off < 2^64)]
  omega

theorem measure_store_operands (s : CPU) {p : Rlp.Baseline.Placement}
    {items dataRegion scratch : Region} {itemsOff dataOff i : Nat} {rs : Array Record} {data : ByteArray}
    (index : s.reg 14#5 = BitVec.ofNat 64 i) (base : s.reg 16#5 = scratch.base + 8#64)
    (inside : i < rs.size) (enough : scratchSize rs.size ≤ scratch.bytes)
    (valid : scratch.Valid) (aligned : scratch.base.toNat % 8 = 0) :
    ∀ row ∈ positionRows s measureStore, ∀ a ∈ row.2.accesses row.1,
      AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p a := by
  have slot : (BitVec.ofNat 64 i <<< 3) + (scratch.base + 8#64) = scratch.base + BitVec.ofNat 64 (8 + 8 * i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 8 + (scratch.base + BitVec.ofNat 64 8) = _
    rw [← BitVec.ofNat_mul, BitVec.add_comm _ (scratch.base + _), BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_comm i]
  unfold scratchSize at enough
  intro row visited
  simp only [positionRows, measureStore, List.mem_cons, List.not_mem_nil, or_false] at visited
  rcases visited with rfl | rfl | rfl | rfl
  all_goals
    intro a member
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at member
  all_goals try (subst a; exact True.intro)
  rcases member with rfl | rfl
  · exact True.intro
  · simp only [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
    simp [base, index, slot, AccessAuthorized, Crypto.RISCV64.Width.bytes, Call.mutableRegions]
    refine ⟨by omega, fun j hj => Or.inr ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)

#print axioms measure_store_operands


theorem measure_prelude_operands {p : Rlp.Baseline.Placement}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (s : CPU) (r0 : s.reg 10#5 = items.base) (r1 : s.reg 11#5 = dataRegion.base)
    (r2 : s.reg 12#5 = scratch.base)
    (table : ItemsAt s.mem.read8 items itemsOff rs) (bytes : ByteListAt s.mem.read8 dataRegion dataOff data)
    (work : Sized s.mem.read8 scratch) :
    ∀ row ∈ positionRows s measurePrelude, ∀ a ∈ row.2.accesses row.1,
      AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p a := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have validInput (r : Region) (valid : r.Valid) (alignBase : r.base.toNat % 8 = 0)
      (member : r ∈ c.inputs) (bytes : 24 ≤ r.bytes) (off : Nat) (within : off + 8 ≤ 24)
      (alignOff : off % 8 = 0) :
      AccessAuthorized c p (.read (r.base + BitVec.ofNat 64 off) .double) := by
    have header : (Region.mk r.base 24).Valid := by
      unfold Region.Valid at valid ⊢
      dsimp only
      omega
    refine ⟨aligned_region_offset valid alignBase alignOff (by omega), ?_⟩
    intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset r valid (off + j) (by change j < 8 at bound; omega)
    have headerByte := caller_region_contains_offset (Region.mk r.base 24) header (off + j) (by change j < 8 at bound; change off + j < 24; omega)
    refine ⟨⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ member)), inside⟩, Or.inl ?_⟩
    simp only [c, Call.inputReadable]
    simp only [c, Call.inputs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact Or.inl (Or.inl headerByte)
    · exact Or.inr (Or.inl headerByte)
  have ii : items ∈ c.inputs := by simp [c, Call.inputs]
  have jj : dataRegion ∈ c.inputs := by simp [c, Call.inputs]
  have fitItems : 24 ≤ items.bytes := by have h := table.1.2.1; have t := table.1.2.2.2.1; omega
  have fitBytes : 24 ≤ dataRegion.bytes := by have h := bytes.1.2.1; have t := bytes.1.2.2.2.1; omega
  have len : AccessAuthorized c p (.read (s.reg 10#5 + 16#64) .double) := by
    rw [r0]; exact validInput items table.1.1.1 table.1.1.2.1 ii fitItems 16 (by decide) (by decide)
  have start : AccessAuthorized c p (.read (s.reg 10#5 + 8#64) .double) := by
    rw [r0]; exact validInput items table.1.1.1 table.1.1.2.1 ii fitItems 8 (by decide) (by decide)
  have bytesStart : AccessAuthorized c p (.read (s.reg 11#5 + 8#64) .double) := by
    rw [r1]; exact validInput dataRegion bytes.1.1.1 bytes.1.1.2.1 jj fitBytes 8 (by decide) (by decide)
  have scratchStart : AccessAuthorized c p (.read (s.reg 12#5) .double) := by
    rw [r2]
    refine ⟨work.2.1, ?_⟩
    intro j bound
    have contained := caller_region_contains_offset scratch work.1 j (Nat.lt_of_lt_of_le bound work.2.2.1)
    have header : (Region.mk scratch.base 8).Valid := by
      have h := work.1
      have count := work.2.2.1
      unfold Region.Valid at h ⊢
      dsimp only
      omega
    refine ⟨⟨scratch, by simp [c, Call.mutableRegions, Call.inputs], contained⟩, Or.inr (Or.inl ?_)⟩
    exact caller_region_contains_offset (Region.mk scratch.base 8) header j bound
  intro row seen a member
  simp only [positionRows, measurePrelude, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at member
  all_goals try (subst a; exact True.intro)
  all_goals
    rcases member with rfl | rfl
    · exact True.intro
    · simpa [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] using (by assumption : AccessAuthorized c p _)

#print axioms measure_prelude_operands

end Rlp.RISCV64
