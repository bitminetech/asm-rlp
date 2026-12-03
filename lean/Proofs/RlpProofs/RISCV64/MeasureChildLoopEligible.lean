import RlpProofs.RISCV64.ScopedControl
import RlpProofs.RISCV64.MeasureControl
import RlpProofs.RISCV64.MeasureRecordOperands
import RlpProofs.RISCV64.MeasureChildEligible

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
/-- Direct children advance by their verified positive record spans. Every
    representable partial sum is exact, and the first unsigned carry exits
    immediately if the complete payload cannot fit in an RV64 word. -/
theorem measure_child_sum_eligible {items scratch : Addr} {s : CPU} {cursor stop total lower : Nat}
    {p : Rlp.Baseline.Placement} {tableMemory : Crypto.Baseline.Memory}
    {itemRegion dataRegion scratchRegion : Crypto.Baseline.Region}
    {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (table : ItemsAt tableMemory itemRegion itemsOff rs)
    (itemAddress : items = itemRegion.base + BitVec.ofNat 64 itemsOff)
    (scratchAddress : scratch = scratchRegion.base)
    (after : lower ≤ cursor)
    (stopInside : stop ≤ rs.size) (partition : Partition rs cursor stop)
    (stopFits : stop < 2^64) (totalFits : total < wordLimit)
    (entry : ChildRegisters p.code.base items scratch cursor stop total s)
    (reads : ChildInputs items scratch cursor stop rs data s) :
    let expected := total + childSum rs data cursor stop
    ∃ out count over, ChildScan p.code.base s count over out ∧
      EligibleControl .measure (.measure itemRegion dataRegion scratchRegion itemsOff dataOff rs data) p
        (SuffixByte scratchRegion.base lower rs.size) s out count ∧
      count ≤ 11 * (childIndices rs cursor stop).length + 1 ∧ out.mem = s.mem ∧
      (over = true ↔ wordLimit ≤ expected) ∧
      (if over then out.pc = Routine.measure.address p.code.base + 0xca#64 else
        out.pc = Routine.measure.address p.code.base + 0x9a#64 ∧ out.reg 30#5 = BitVec.ofNat 64 expected) := by
  let call := Call.measure itemRegion dataRegion scratchRegion itemsOff dataOff rs data
  induction partition generalizing s total with
  | done stop =>
    have equal : s.reg 28#5 = s.reg 7#5 := entry.cursorReg.trans entry.stopReg.symm
    let out := measureChildGuard.step s
    have effect := measure_child_done s equal
    have exactPC : out.pc = Routine.measure.address p.code.base + 0x9a#64 := by
      rw [effect.1, entry.pc, BitVec.add_assoc]
      rfl
    have same : out.reg 30#5 = s.reg 30#5 := by
      have registers : out.regs = s.regs := effect.2.1
      simp only [CPU.reg, registers]
    rw [childSum_done, Nat.add_zero]
    have linked : ControlPath .measure p.code.base s [(s, measureChildGuard)] out :=
      .cons entry.pc (by decide +kernel) (.nil _)
    have scope : EligibleRows call p (SuffixByte scratchRegion.base lower rs.size) [(s, measureChildGuard)] := by
      intro row hit a seen
      obtain rfl := List.mem_singleton.mp hit
      change a ∈ [Access.fetch s.pc 4] at seen
      obtain rfl := List.mem_singleton.mp seen
      exact True.intro
    exact ⟨out, 1, false, .done s entry.pc equal, ⟨_, linked, by change 1 ≤ 1; decide, scope⟩, by omega, effect.2.2,
      by simp [Nat.not_le_of_lt totalFits], exactPC, same.trans entry.sumReg⟩
  | @next cursor stop inside positive rest ih =>
    have restOrdered := rest.ordered
    have more : cursor < stop := by omega
    obtain ⟨spanWord, lenWord⟩ := reads cursor (Nat.le_refl _) more
    have spanRead : WordAt s.mem.read8 (s.reg 13#5) (32 * cursor + 24) (recordAt rs cursor).items := by
      simpa only [entry.itemsReg] using spanWord
    have covered : EligibleRows call p (SuffixByte scratchRegion.base lower rs.size) (positionRows s measureChild) :=
      measure_child_eligible s table (by omega) after
        entry.cursorReg (entry.itemsReg.trans itemAddress)
        (entry.scratchReg.trans (congrArg (· + 8#64) scratchAddress))
    let length := subtreeLength rs data cursor
    by_cases carry : wordLimit ≤ total + length
    · have effect := measure_child_carry s entry.scratchReg entry.cursorReg entry.stopReg entry.sumReg
        more stopFits lenWord totalFits carry
      have target : (runMeasureChildCarry s).pc = Routine.measure.address p.code.base + 0xca#64 := by
        rw [effect.1, entry.pc, BitVec.add_assoc]
        rfl
      have shortened : EligibleRows call p (SuffixByte scratchRegion.base lower rs.size) (positionRows s (measureChild.take 6)) := by
        rw [positionRows_take]
        exact covered.take 6
      refine ⟨_, 6, true, .overflow s entry.pc target,
        ⟨_, measure_child_carry_control s entry.pc target, by change 6 ≤ 6; decide, shortened⟩, ?_, effect.2, ?_, target⟩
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
      have updated : ChildRegisters p.code.base items scratch (cursor + (recordAt rs cursor).items) stop (total + length) next :=
        ⟨fields.1.trans entry.pc, (ptr 13#5 (by decide) (by decide) (by decide)).trans entry.itemsReg,
          (ptr 16#5 (by decide) (by decide) (by decide)).trans entry.scratchReg, fields.2.2.1,
          (ptr 7#5 (by decide) (by decide) (by decide)).trans entry.stopReg, fields.2.2.2.1⟩
      have laterReads : ChildInputs items scratch (cursor + (recordAt rs cursor).items) stop rs data next := by
        intro j lower upper
        have memory : next.mem = s.mem := fields.2.1
        simpa only [memory] using reads j (by omega) upper
      obtain ⟨out, count, over, later, authorized, budget, memory, overflow, result⟩ :=
        ih (by omega) stopInside stopFits fits updated laterReads
      have current : EligibleControl .measure call p (SuffixByte scratchRegion.base lower rs.size) s next 11 :=
        ⟨_, measure_child_iteration_control s entry.pc fields.1, by change 11 ≤ 11; decide, covered⟩
      rw [childSum_next data more positive, ← Nat.add_assoc]
      refine ⟨out, 11+count, over, .step entry.pc fields.1 later, current.append authorized, ?_,
        memory.trans fields.2.1, overflow, result⟩
      rw [childIndices, if_pos more, Nat.max_eq_right positive, List.length_cons]
      omega


#print axioms measure_child_sum_eligible

end Rlp.RISCV64
