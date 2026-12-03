import RlpProofs.RISCV64.MeasureLeafControl
import RlpProofs.RISCV64.MeasureHeaderEligible
import RlpProofs.RISCV64.MeasureRecordEligible

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Baseline (Memory Region)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem measure_leaf_eligible (s : CPU) {p : Rlp.Baseline.Placement} {extra : Addr → Prop}
    {items dataRegion scratch : Region} {itemsOff dataOff i offset bytesLen : Nat} {rs : Array Record} {data : ByteArray}
    {memory : Memory} (table : ItemsAt memory items itemsOff rs) (payload : ByteListAt memory dataRegion dataOff data)
    (index : i < rs.size) (selectedInside : bytesLen = 1 → offset < data.size)
    (point : s.reg 17#5 = (items.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i))
    (dataBase : s.reg 15#5 = dataRegion.base + BitVec.ofNat 64 dataOff)
    (pc : s.pc = Routine.measure.address p.code.base + 0x30#64)
    (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 bytesLen)
    (offWord : WordAt s.mem.read8 (s.reg 17#5) 8 offset)
    (selected : bytesLen = 1 →
      s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 offset) = data[offset]!.toBitVec) :
    let call := Call.measure items dataRegion scratch itemsOff dataOff rs data
    EligibleControl .measure call p extra s
      (runMeasureLeaf s (decide (bytesLen = 1)) (decide (data[offset]! < 0x80))) 46 := by
  let call := Call.measure items dataRegion scratch itemsOff dataOff rs data
  let single := decide (bytesLen = 1)
  let low := decide (data[offset]! < 0x80)
  let sample := data[offset]!.toBitVec
  have sampleLow : sample.toNat < 128 ↔ data[offset]! < 0x80 := Iff.rfl
  have singletonScope (len : bytesLen = 1) : EligibleRows call p extra (positionRows s measureLowLeaf) :=
    measure_single_leaf_eligible s table payload index (selectedInside len) point dataBase one (len ▸ lenWord) offWord
  by_cases special : (single && low) = true
  · have len : bytesLen = 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp special).1
    have small : sample.toNat < 128 := sampleLow.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp special).2)
    change EligibleControl .measure call p extra s (runMeasureLeaf s single low) 46
    have evaluated : runMeasureLeaf s single low = runMeasureLowLeaf s := by simp only [runMeasureLeaf, if_pos special]
    rw [evaluated]
    exact ⟨_, measure_low_leaf_control s sample pc one (len ▸ lenWord) offWord (selected len) small, by change 9 ≤ 46; decide, singletonScope len⟩
  · let start := if single then runLeafIfSingle s else runLeafIfMultiple s
    have first : EligibleControl .measure call p extra s start 7 ∧
        start.pc = Routine.measure.address p.code.base + 0x4e#64 := by
      by_cases len : bytesLen = 1
      · have high : 128 ≤ sample.toNat := by
          by_contra lt
          exact special (Bool.and_eq_true_iff.mpr ⟨decide_eq_true len, decide_eq_true (sampleLow.mp (by omega))⟩)
        have branch := (measure_leaf_high_single s sample one (len ▸ lenWord) offWord (selected len) high).1
        have endPC : start.pc = Routine.measure.address p.code.base + 0x4e#64 := by
          simpa [start, single, len, pc, BitVec.add_assoc] using branch
        have safe : EligibleRows call p extra (positionRows s (measureLowLeaf.take 7)) := by
          rw [positionRows_take]
          exact (singletonScope len).take 7
        exact ⟨⟨_, by simpa [start, single, len] using measure_single_leaf_prefix s pc one (len ▸ lenWord),
          by change 7 ≤ 7; decide, safe⟩, endPC⟩
      · have branch := (measure_leaf_multiple s one lenWord len).1
        have endPC : start.pc = Routine.measure.address p.code.base + 0x4e#64 := by
          simpa [start, single, len, pc, BitVec.add_assoc] using branch
        have safe : EligibleRows call p extra (positionRows s (measureLowLeaf.take 2)) := by
          intro row seen a visited
          change row ∈ [(s, (measureLowLeaf[0]).2), ((measureLowLeaf[0]).2.step s, (measureLowLeaf[1]).2)]
            at seen
          simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
          rcases seen with rfl | rfl
          · simp [measureLowLeaf, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
                Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at visited
            rcases visited with rfl | rfl
            · exact True.intro
            · rw [point, BitVec.add_assoc, ← BitVec.ofNat_add]
              exact record_read_eligible table index (slot := 16) (by decide)
          · simp [measureLowLeaf, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
                Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at visited
            subst a
            exact True.intro
        exact ⟨⟨_, by simpa [start, single, len] using measure_nonsingle_leaf_prefix s pc,
          by change 2 ≤ 7; decide, safe⟩, endPC⟩
    obtain ⟨⟨steps, prior, budget, firstScope⟩, atStart⟩ := first
    obtain ⟨later, suffix, fuel, laterScope⟩ := HeaderLoop.leaf.finish_eligible (c := call) (extra := extra) start atStart
    let sized := HeaderLoop.leaf.addStep (HeaderLoop.leaf.calculate start)
    have composed := prior.append suffix
    have equation : runMeasureLeaf s single low =
        (if sized.pc == s.pc + 0x9a#64 then sized else measureStoreJump.step sized) := by
      simp only [runMeasureLeaf, if_neg special]
      rfl
    change EligibleControl .measure call p extra s (runMeasureLeaf s single low) 46
    rw [equation]
    split <;> rename_i branch
    · exact ⟨_, composed, by rw [List.length_append]; omega, firstScope.append laterScope⟩
    · have notCarry : ¬ wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat := by
        intro over
        have next := (HeaderLoop.leaf.finish_effect start).2.2
        change sized.pc = start.pc +
          (if wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat then 0x7c#64 else 0x1c#64) at next
        rw [if_pos over, atStart, BitVec.add_assoc] at next
        exact branch (beq_iff_eq.mpr (by rw [next, pc, BitVec.add_assoc]; rfl))
      have jumpPC : sized.pc = Routine.measure.address p.code.base + 0x6a#64 := by
        have next := (HeaderLoop.leaf.finish_effect start).2.2
        change sized.pc = start.pc +
          (if wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat then 0x7c#64 else 0x1c#64) at next
        rw [if_neg notCarry, atStart, BitVec.add_assoc] at next
        exact next
      have finalScope : EligibleRows call p extra [(sized, measureStoreJump)] :=
        eligible_free_rows [(0, measureStoreJump)] sized (by decide)
      refine ⟨_, composed.append (.cons jumpPC (HeaderLoop.leaf.add_sites.2.2) (.nil _)),
        ?_, (firstScope.append laterScope).append finalScope⟩
      rw [List.length_append, List.length_append]
      change steps.length + later.length + 1 ≤ 46
      omega


#print axioms measure_leaf_eligible

end Rlp.RISCV64
