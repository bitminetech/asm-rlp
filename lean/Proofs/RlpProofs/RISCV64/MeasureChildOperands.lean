import RlpProofs.RISCV64.MeasureRecordOperands
import RlpProofs.RISCV64.MeasureFrame

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem branchReg (condition : Prop) [Decidable condition] (s : CPU) (target : Addr) (width : Nat)
    (reg : Crypto.RISCV64.Reg) :
    (if condition then {s with pc := target} else s.advance width).reg reg = s.reg reg := by
  split <;> rfl

private theorem branchMem (condition : Prop) [Decidable condition] (s : CPU) (target : Addr) (width : Nat) :
    (if condition then {s with pc := target} else s.advance width).mem = s.mem := by
  split <;> rfl

theorem measure_scratch_read_operand {p : Rlp.Baseline.Placement}
    {items dataRegion scratch : Region} {itemsOff dataOff i : Nat} {rs : Array Record} {data : ByteArray}
    (index : i < rs.size) (enough : scratchSize rs.size ≤ scratch.bytes)
    (valid : scratch.Valid) (aligned : scratch.base.toNat % 8 = 0) :
    AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p
      (.read (cellAt scratch.base i) .double) := by
  unfold scratchSize at enough
  have cap := valid
  unfold Region.Valid at cap
  have off : 8 + 8 * i < scratch.bytes := by omega
  have offsetFits : 8 + 8 * i < 2^64 := by omega
  have addrFits : scratch.base.toNat + (8 + 8 * i) < 2^64 := by omega
  refine ⟨?_, ?_⟩
  · change (cellAt scratch.base i).toNat % 8 = 0
    simp only [cellAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFits, Nat.mod_eq_of_lt addrFits]
    omega
  · intro lane byte
    change lane < 8 at byte
    have inside : scratch.Contains (cellAt scratch.base i + BitVec.ofNat 64 lane) := by
      rw [cellAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset scratch valid _ (by omega)
    refine ⟨⟨scratch, by simp [Call.mutableRegions, Call.inputs], inside⟩, ?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨scratch, by simp [Call.mutableRegions], inside⟩))

theorem measure_child_operands (s : CPU) {p : Rlp.Baseline.Placement} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff i : Nat}
    {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) (index : i < rs.size)
    (enough : scratchSize rs.size ≤ scratch.bytes)
    (valid : scratch.Valid) (aligned : scratch.base.toNat % 8 = 0)
    (cursor : s.reg 28#5 = BitVec.ofNat 64 i)
    (itemBase : s.reg 13#5 = items.base + BitVec.ofNat 64 itemsOff)
    (scratchBase : s.reg 16#5 = scratch.base + 8#64) :
    ∀ row ∈ positionRows s measureChild, ∀ a ∈ row.2.accesses row.1,
      AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p a := by
  have cell : (BitVec.ofNat 64 i <<< 3) + (scratch.base + 8#64) = cellAt scratch.base i := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 8 + (scratch.base + BitVec.ofNat 64 8) = _
    rw [← BitVec.ofNat_mul, BitVec.add_comm _ (scratch.base + _), BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_comm i]
    rfl
  have entry : (BitVec.ofNat 64 i <<< 5) + (items.base + BitVec.ofNat 64 itemsOff) + 24#64 =
      (items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i + 24) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 32 + (items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 24 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm i, BitVec.add_comm _ (items.base + _),
      BitVec.add_assoc, ← BitVec.ofNat_add]
  intro row member a visited
  simp only [positionRows, measureChild, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, measureChildGuard] at visited
  all_goals try (subst a; exact True.intro)
  · rcases visited with rfl | rfl
    · exact True.intro
    · simp [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, measureChildGuard,
        branchReg, branchMem, cursor, scratchBase, cell]
      exact measure_scratch_read_operand index enough valid aligned
  · rcases visited with rfl | rfl
    · exact True.intro
    · let afterCarry := applySites s (measureChild.take 6)
      have protect (reg : Crypto.RISCV64.Reg) (chosen : reg ∈ ([13#5,28#5] : List Crypto.RISCV64.Reg)) :
          afterCarry.reg reg = s.reg reg := by
        have checked : ([13#5,28#5] : List Crypto.RISCV64.Reg).all
            (fun reg => (measureChild.take 6).all (fun row => decide (reg ∉ measureWrites row.2))) = true := by decide +kernel
        apply measure_frame_rows
        intro row placed
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked reg chosen) row placed)
      have exactCursor := (protect 28#5 (by decide)).trans cursor
      have exactBase := (protect 13#5 (by decide)).trans itemBase
      let sh := (measureChild[6]).2
      let add := (measureChild[7]).2
      change AccessAuthorized (.measure items dataRegion scratch itemsOff dataOff rs data) p
        (.read ((add.step (sh.step afterCarry)).reg 29#5 + 24#64) .double)
      have correct : (add.step (sh.step afterCarry)).reg 29#5 + 24#64 =
          (items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i + 24) := by
        have reg : ((afterCarry.advance 4).put 29#5 (afterCarry.reg 28#5 <<< 5)).reg 13#5 =
            afterCarry.reg 13#5 := by simp
        change ((((afterCarry.advance 4).put 29#5 (afterCarry.reg 28#5 <<< 5)).advance 2).put 29#5
          (((afterCarry.advance 4).put 29#5 (afterCarry.reg 28#5 <<< 5)).reg 29#5 +
            ((afterCarry.advance 4).put 29#5 (afterCarry.reg 28#5 <<< 5)).reg 13#5)).reg 29#5 + 24#64 = _
        simp [reg, exactCursor, exactBase, entry]
      rw [correct]
      exact record_read_operand table index (slot := 24) (by decide) (by decide)

#print axioms measure_child_operands

end Rlp.RISCV64
