import RlpProofs.RISCV64.MeasureChild
import RlpProofs.ChildSum

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Rlp.Reference Rlp.Layout

structure ChildRegisters (base items scratch : Addr) (cursor stop total : Nat) (s : CPU) : Prop where
  pc : s.pc = Routine.measure.address base + 0x78#64
  itemsReg : s.reg 13#5 = items
  scratchReg : s.reg 16#5 = scratch + 8#64
  cursorReg : s.reg 28#5 = BitVec.ofNat 64 cursor
  stopReg : s.reg 7#5 = BitVec.ofNat 64 stop
  sumReg : s.reg 30#5 = BitVec.ofNat 64 total

def ChildInputs (items scratch : Addr) (cursor stop : Nat) (rs : Array Record) (data : ByteArray) (s : CPU) : Prop :=
  ∀ j, cursor ≤ j → j < stop →
    WordAt s.mem.read8 items (32 * j + 24) (recordAt rs j).items ∧
    WordAt s.mem.read8 scratch (8 + 8 * j) (subtreeLength rs data j)

/-- The child scan executes only the checked child-iteration blocks.
    Its last block takes the completed-list or overflow branch. -/
inductive ChildScan (base : Addr) : CPU → Nat → Bool → CPU → Prop where
  | done (s : CPU) (pc : s.pc = Routine.measure.address base + 0x78#64)
      (equal : s.reg 28#5 = s.reg 7#5) :
      ChildScan base s 1 false (measureChildGuard.step s)
  | overflow (s : CPU) (pc : s.pc = Routine.measure.address base + 0x78#64)
      (target : (runMeasureChildCarry s).pc = Routine.measure.address base + 0xca#64) :
      ChildScan base s 6 true (runMeasureChildCarry s)
  | step {s out : CPU} {count : Nat} {overflowed : Bool}
      (pc : s.pc = Routine.measure.address base + 0x78#64)
      (back : (runMeasureChild s).pc = s.pc)
      (tail : ChildScan base (runMeasureChild s) count overflowed out) :
      ChildScan base s (11 + count) overflowed out

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
/-- Direct children advance by their verified positive record spans. Every
    representable partial sum is exact, and the first unsigned carry exits
    immediately if the complete payload cannot fit in an RV64 word. -/
theorem measure_child_sum {base items scratch : Addr} {s : CPU} {cursor stop total : Nat}
    {rs : Array Record} {data : ByteArray} (partition : Partition rs cursor stop)
    (stopFits : stop < 2^64) (totalFits : total < wordLimit)
    (entry : ChildRegisters base items scratch cursor stop total s)
    (reads : ChildInputs items scratch cursor stop rs data s) :
    let expected := total + childSum rs data cursor stop
    ∃ out count over, ChildScan base s count over out ∧
      count ≤ 11 * (childIndices rs cursor stop).length + 1 ∧ out.mem = s.mem ∧
      (over = true ↔ wordLimit ≤ expected) ∧
      (if over then out.pc = Routine.measure.address base + 0xca#64 else
        out.pc = Routine.measure.address base + 0x9a#64 ∧ out.reg 30#5 = BitVec.ofNat 64 expected) := by
  induction partition generalizing s total with
  | done stop =>
    have equal : s.reg 28#5 = s.reg 7#5 := entry.cursorReg.trans entry.stopReg.symm
    let out := measureChildGuard.step s
    have effect := measure_child_done s equal
    have exactPC : out.pc = Routine.measure.address base + 0x9a#64 := by
      rw [effect.1, entry.pc, BitVec.add_assoc]
      rfl
    have same : out.reg 30#5 = s.reg 30#5 := by
      have registers : out.regs = s.regs := effect.2.1
      simp only [CPU.reg, registers]
    rw [childSum_done, Nat.add_zero]
    exact ⟨out, 1, false, .done s entry.pc equal, by omega, effect.2.2,
      by simp [Nat.not_le_of_lt totalFits], exactPC, same.trans entry.sumReg⟩
  | @next cursor stop inside positive rest ih =>
    have restOrdered := rest.ordered
    have more : cursor < stop := by omega
    obtain ⟨spanWord, lenWord⟩ := reads cursor (Nat.le_refl _) more
    have spanRead : WordAt s.mem.read8 (s.reg 13#5) (32 * cursor + 24) (recordAt rs cursor).items := by
      simpa only [entry.itemsReg] using spanWord
    let length := subtreeLength rs data cursor
    by_cases carry : wordLimit ≤ total + length
    · have effect := measure_child_carry s entry.scratchReg entry.cursorReg entry.stopReg entry.sumReg
        more stopFits lenWord totalFits carry
      have target : (runMeasureChildCarry s).pc = Routine.measure.address base + 0xca#64 := by
        rw [effect.1, entry.pc, BitVec.add_assoc]
        rfl
      refine ⟨_, 6, true, .overflow s entry.pc target, ?_, effect.2, ?_, target⟩
      · rw [childIndices, if_pos more, Nat.max_eq_right positive, List.length_cons]
        omega
      · rw [childSum_next data more positive]
        simp only [true_iff (p := _)]
        omega
    · have fits : total + length < 2^64 := Nat.lt_of_not_ge carry
      have fields := measure_child_effect s entry.scratchReg entry.cursorReg entry.stopReg entry.sumReg
        more stopFits lenWord spanRead fits
      let next := runMeasureChild s
      have ptr := fields.2.2.2.2
      have updated : ChildRegisters base items scratch (cursor + (recordAt rs cursor).items) stop (total + length) next :=
        ⟨fields.1.trans entry.pc, (ptr 13#5 (by decide) (by decide) (by decide)).trans entry.itemsReg,
          (ptr 16#5 (by decide) (by decide) (by decide)).trans entry.scratchReg, fields.2.2.1,
          (ptr 7#5 (by decide) (by decide) (by decide)).trans entry.stopReg, fields.2.2.2.1⟩
      have laterReads : ChildInputs items scratch (cursor + (recordAt rs cursor).items) stop rs data next := by
        intro j lower upper
        have memory : next.mem = s.mem := fields.2.1
        simpa only [memory] using reads j (by omega) upper
      obtain ⟨out, count, over, later, budget, memory, overflow, result⟩ := ih stopFits fits updated laterReads
      rw [childSum_next data more positive, ← Nat.add_assoc]
      refine ⟨out, 11+count, over, .step entry.pc fields.1 later, ?_, memory.trans fields.2.1, overflow, result⟩
      rw [childIndices, if_pos more, Nat.max_eq_right positive, List.length_cons]
      omega

#print axioms measure_child_sum

end Rlp.RISCV64
