import RlpProofs.RISCV64.MeasureRecordOperands
import RlpProofs.RISCV64.MeasureSelect

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem measure_selector_operands (s : CPU) {p : Rlp.Baseline.Placement} {memory : Crypto.Baseline.Memory}
    {items dataRegion scratch : Region} {itemsOff dataOff i : Nat} {rs : Array Record} {data : ByteArray}
    (table : ItemsAt memory items itemsOff rs) (index : i < rs.size)
    (limit : i + 1 < 2^64)
    (pos : s.reg 14#5 = BitVec.ofNat 64 (i + 1))
    (itemBase : s.reg 13#5 = items.base + BitVec.ofNat 64 itemsOff) :
    ∀ row ∈ positionRows s measureSelect, ∀ a ∈ row.2.accesses row.1,
      AccessAuthorized (Call.measure items dataRegion scratch itemsOff dataOff rs data) p a := by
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
    have grant := record_read_operand (p := p) (dataRegion := dataRegion) (scratch := scratch)
      (dataOff := dataOff) (data := data) table index (slot := 0) (by decide) (by decide)
    simpa only [Nat.add_zero] using grant

#print axioms measure_selector_operands



end Rlp.RISCV64
