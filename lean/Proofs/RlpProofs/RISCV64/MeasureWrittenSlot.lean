import RlpProofs.RISCV64.MeasureEligibleFree

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Rlp.Baseline (Event Placement)
open Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem measure_store_writes_slot (s : CPU) {scratch : Addr} {i : Nat}
    (index : s.reg 14#5 = BitVec.ofNat 64 i) (base : s.reg 16#5 = scratch + 8#64)
    (lane : Nat) (inside : lane < 8) :
    ∃ event ∈ (positionRows s measureStore).map (fun row => observation row.2 row.1),
      cellAt scratch i + BitVec.ofNat 64 lane ∈ event.writes := by
  let shift := measureStore[0].2
  let add := measureStore[1].2
  let store := measureStore[2].2
  let before := add.step (shift.step s)
  refine ⟨observation store before, ?_, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨(before, store), ?_, rfl⟩
    change (before, store) ∈ (s, shift) :: (shift.step s, add) :: (before, store) :: _
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · have addr : before.reg 29#5 = cellAt scratch i := by
      change (((s.advance 4).put 29#5 (s.reg 14#5 <<< 3)).advance 2 |>.put
        29#5 (((s.advance 4).put 29#5 (s.reg 14#5 <<< 3)).reg 29#5 +
          ((s.advance 4).put 29#5 (s.reg 14#5 <<< 3)).reg 16#5)).reg 29#5 = _
      simp [index, base, cellAt]
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 i * BitVec.ofNat 64 8 + (scratch + BitVec.ofNat 64 8) = _
      rw [← BitVec.ofNat_mul, BitVec.add_comm _ (scratch + _), BitVec.add_assoc,
        ← BitVec.ofNat_add, Nat.mul_comm i]
    change cellAt scratch i + BitVec.ofNat 64 lane ∈ addressSpan (before.reg 29#5 + 0#64) 8
    rw [addr, BitVec.add_zero]
    exact List.mem_map.mpr ⟨lane, List.mem_range.mpr inside, rfl⟩

theorem measure_store_eligible {c : Call} {p : Placement} {extra : Addr → Prop} (s : CPU) :
    EligibleRows c p extra (positionRows s measureStore) := by
  intro row seen access member
  simp only [positionRows, measureStore, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at member
    first | (subst access; exact True.intro) | (rcases member with rfl | rfl <;> exact True.intro)

#print axioms measure_store_writes_slot

end Rlp.RISCV64
