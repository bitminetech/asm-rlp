import RlpProofs.RISCV64.ControlPath
import RlpProofs.RISCV64.MeasureLeafValue
import RlpProofs.RISCV64.MeasureHeaderControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

theorem measure_low_leaf_control {base : Addr} (s : CPU) (b : BitVec 8) {offset : Nat}
    (pc : s.pc = Routine.measure.address base + 0x30#64)
    (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 1)
    (offWord : WordAt s.mem.read8 (s.reg 17#5) 8 offset)
    (read : s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 offset) = b)
    (low : b.toNat < 128) :
    ControlPath .measure base s (positionRows s measureLowLeaf) (runMeasureLowLeaf s) := by
  have size := read_word_at lenWord
  have atOffset := read_word_at offWord
  have source : s.mem.read8 (BitVec.ofNat 64 offset + s.reg 15#5) = b := by rwa [BitVec.add_comm]
  have fits : (b.zeroExtend 64).ult 128#64 = true := by
    apply decide_eq_true
    change (b.setWidth 64).toNat < 128
    rwa [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  apply ControlPath.of_rows measureLowLeaf measure_low_leaf_sites
  intro j bound
  have short : j < 9 := bound
  interval_cases j <;> simp [measureLowLeaf, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, pc, BitVec.add_assoc, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Branch.taken, one, size, atOffset, source, fits]

theorem measure_single_leaf_prefix {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0x30#64)
    (one : s.reg 6#5 = 1#64) (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 1) :
    ControlPath .measure base s (positionRows s (measureLowLeaf.take 7)) (runLeafIfSingle s) := by
  have size := read_word_at lenWord
  apply ControlPath.of_rows (measureLowLeaf.take 7)
  · exact fun row member => measure_low_leaf_sites row (List.mem_of_mem_take member)
  · intro j bound
    have short : j < 7 := bound
    interval_cases j <;> simp [measureLowLeaf, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, pc, BitVec.add_assoc, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Branch.taken, one, size]

theorem measure_nonsingle_leaf_prefix {base : Addr} (s : CPU)
    (pc : s.pc = Routine.measure.address base + 0x30#64) :
    ControlPath .measure base s (positionRows s (measureLowLeaf.take 2)) (runLeafIfMultiple s) := by
  apply ControlPath.of_rows (measureLowLeaf.take 2)
  · exact fun row member => measure_low_leaf_sites row (List.mem_of_mem_take member)
  · intro j bound
    have short : j < 2 := bound
    interval_cases j <;> simp [measureLowLeaf, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, pc, BitVec.add_assoc]

theorem HeaderLoop.finish_control {base : Addr} (h : HeaderLoop) (s : CPU)
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.prepareOffset) :
    ∃ rows, ControlPath .measure base s rows (h.addStep (h.calculate s)) ∧ rows.length ≤ 30 := by
  obtain ⟨prefixRows, counted, size⟩ := h.calculate_control s pc
  let next := h.calculate s
  have nextPC : next.pc = Routine.measure.address base + BitVec.ofNat 64 h.addOffset := by
    rw [(h.calculate_effect s).1, pc, BitVec.add_assoc]
    cases h <;> rfl
  have guardPC : (h.addLength.step next).pc = Routine.measure.address base + BitVec.ofNat 64 (h.addOffset + 2) := by
    change next.pc + 2#64 = _
    rw [nextPC, BitVec.ofNat_add, BitVec.add_assoc]
  have after := ControlPath.cons nextPC h.add_sites.1 (ControlPath.cons guardPC h.add_sites.2.1 (.nil _))
  refine ⟨_, counted.append after, ?_⟩
  rw [List.length_append]
  change prefixRows.length + 2 ≤ 30
  omega

theorem measure_leaf_control {base : Addr} (s : CPU) {offset bytesLen : Nat} (data : ByteArray)
    (pc : s.pc = Routine.measure.address base + 0x30#64)
    (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 bytesLen)
    (offWord : WordAt s.mem.read8 (s.reg 17#5) 8 offset)
    (selected : bytesLen = 1 →
      s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 offset) = data[offset]!.toBitVec) :
    ∃ rows, ControlPath .measure base s rows
      (runMeasureLeaf s (decide (bytesLen = 1)) (decide (data[offset]! < 0x80))) ∧ rows.length ≤ 46 := by
  let single := decide (bytesLen = 1)
  let low := decide (data[offset]! < 0x80)
  let sample := data[offset]!.toBitVec
  have sampleLow : sample.toNat < 128 ↔ data[offset]! < 0x80 := Iff.rfl
  by_cases special : (single && low) = true
  · have len : bytesLen = 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp special).1
    have small : sample.toNat < 128 := sampleLow.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp special).2)
    change ∃ rows, ControlPath .measure base s rows (runMeasureLeaf s single low) ∧ rows.length ≤ 46
    have evaluated : runMeasureLeaf s single low = runMeasureLowLeaf s := by simp only [runMeasureLeaf, if_pos special]
    rw [evaluated]
    exact ⟨_, measure_low_leaf_control s sample pc one (len ▸ lenWord) offWord (selected len) small, by change 9 ≤ 46; decide⟩
  · let start := if single then runLeafIfSingle s else runLeafIfMultiple s
    have first : ∃ rows, ControlPath .measure base s rows start ∧ rows.length ≤ 7 ∧
        start.pc = Routine.measure.address base + 0x4e#64 := by
      by_cases len : bytesLen = 1
      · have high : 128 ≤ sample.toNat := by
          by_contra lt
          exact special (Bool.and_eq_true_iff.mpr ⟨decide_eq_true len, decide_eq_true (sampleLow.mp (by omega))⟩)
        have branch := (measure_leaf_high_single s sample one (len ▸ lenWord) offWord (selected len) high).1
        have endPC : start.pc = Routine.measure.address base + 0x4e#64 := by
          simpa [start, single, len, pc, BitVec.add_assoc] using branch
        exact ⟨_, by simpa [start, single, len] using measure_single_leaf_prefix s pc one (len ▸ lenWord), by change 7 ≤ 7; decide, endPC⟩
      · have branch := (measure_leaf_multiple s one lenWord len).1
        have endPC : start.pc = Routine.measure.address base + 0x4e#64 := by
          simpa [start, single, len, pc, BitVec.add_assoc] using branch
        exact ⟨_, by simpa [start, single, len] using measure_nonsingle_leaf_prefix s pc, by change 2 ≤ 7; decide, endPC⟩
    obtain ⟨steps, prior, budget, atStart⟩ := first
    obtain ⟨later, suffix, fuel⟩ := HeaderLoop.leaf.finish_control start atStart
    let sized := HeaderLoop.leaf.addStep (HeaderLoop.leaf.calculate start)
    have composed := prior.append suffix
    have equation : runMeasureLeaf s single low =
        (if sized.pc == s.pc + 0x9a#64 then sized else measureStoreJump.step sized) := by
      simp only [runMeasureLeaf, if_neg special]
      rfl
    change ∃ rows, ControlPath .measure base s rows (runMeasureLeaf s single low) ∧ rows.length ≤ 46
    rw [equation]
    split <;> rename_i branch
    · exact ⟨_, composed, by rw [List.length_append]; omega⟩
    · have notCarry : ¬ wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat := by
        intro over
        have next := (HeaderLoop.leaf.finish_effect start).2.2
        change sized.pc = start.pc +
          (if wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat then 0x7c#64 else 0x1c#64) at next
        rw [if_pos over, atStart, BitVec.add_assoc] at next
        exact branch (beq_iff_eq.mpr (by rw [next, pc, BitVec.add_assoc]; rfl))
      have jumpPC : sized.pc = Routine.measure.address base + 0x6a#64 := by
        have next := (HeaderLoop.leaf.finish_effect start).2.2
        change sized.pc = start.pc +
          (if wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat then 0x7c#64 else 0x1c#64) at next
        rw [if_neg notCarry, atStart, BitVec.add_assoc] at next
        exact next
      refine ⟨_, composed.append (.cons jumpPC (HeaderLoop.leaf.add_sites.2.2) (.nil _)), ?_⟩
      rw [List.length_append, List.length_append]
      change steps.length + later.length + 1 ≤ 46
      omega

#print axioms measure_leaf_control

end Rlp.RISCV64
