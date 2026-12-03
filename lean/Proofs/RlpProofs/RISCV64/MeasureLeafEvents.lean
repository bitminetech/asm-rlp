import RlpProofs.RISCV64.MeasureHeaderEvents
import RlpProofs.RISCV64.MeasureLeafControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem measure_leaf_events (s : CPU) {base row dataBase : Addr}
    {offset bytesLen : Nat} {data : ByteArray}
    (point : s.reg 17#5 = row) (dataEq : s.reg 15#5 = dataBase)
    (pc : s.pc = Routine.measure.address base + 0x30#64) (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 bytesLen)
    (offWord : WordAt s.mem.read8 (s.reg 17#5) 8 offset)
    (selected : bytesLen = 1 →
      s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 offset) = data[offset]!.toBitVec) :
    let low := decide (data[offset]! < 0x80)
    ∃ rows, ControlPath .measure base s rows (runMeasureLeaf s (decide (bytesLen = 1)) low) ∧
      blockObservations rows =
        (measureLeafEvents row (dataBase + BitVec.ofNat 64 offset) bytesLen low).map
          (MeasureEventSite.atBase (Routine.measure.address base)) := by
  let single := decide (bytesLen = 1)
  let low := decide (data[offset]! < 0x80)
  let sample := data[offset]!.toBitVec
  have sampleLow : sample.toNat < 128 ↔ data[offset]! < 0x80 := Iff.rfl
  have dataAddr : s.reg 15#5 + BitVec.ofNat 64 offset = dataBase + BitVec.ofNat 64 offset := by rw [dataEq]
  change ∃ rows, ControlPath .measure base s rows (runMeasureLeaf s single low) ∧ _
  by_cases special : (single && low) = true
  · obtain ⟨isOne, isLow⟩ := Bool.and_eq_true_iff.mp special
    have len : bytesLen = 1 := of_decide_eq_true isOne
    have small : sample.toNat < 128 := sampleLow.mpr (of_decide_eq_true isLow)
    have byte : s.mem.read8 (dataBase + BitVec.ofNat 64 offset) = sample := by rw [← dataAddr]; exact selected len
    refine ⟨positionRows s measureLowLeaf, ?_, ?_⟩
    · simpa only [runMeasureLeaf, if_pos special] using
        measure_low_leaf_control s sample pc one (len ▸ lenWord) offWord (selected len) small
    · change blockObservations (positionRows s measureLowLeaf) =
        (measureLeafEvents row (dataBase + BitVec.ofNat 64 offset) bytesLen low).map _
      have events := measure_leaf_low_event_blocks s pc point dataAddr one (len ▸ lenWord) offWord byte small
      simpa only [measureLeafEvents, ← show decide (bytesLen = 1) = single from rfl,
        len, isLow, decide_true, Bool.true_and, if_true, List.append_nil] using events
  · let start := if single then runLeafIfSingle s else runLeafIfMultiple s
    have first : (∃ rows, ControlPath .measure base s rows start ∧
        blockObservations rows =
          (measureLeafPrefixEvents row (dataBase + BitVec.ofNat 64 offset) bytesLen low).map
            (MeasureEventSite.atBase (Routine.measure.address base))) ∧
        start.pc = Routine.measure.address base + 0x4e#64 ∧ (start.reg 7#5).toNat = bytesLen := by
      by_cases len : bytesLen = 1
      · have high : 128 ≤ sample.toNat := by
          by_contra lt
          exact special (Bool.and_eq_true_iff.mpr ⟨decide_eq_true len,
            decide_eq_true (sampleLow.mp (by omega))⟩)
        have effects := measure_leaf_high_single s sample one (len ▸ lenWord) offWord (selected len) high
        have length : start.reg 7#5 = BitVec.ofNat 64 bytesLen := by simpa [start, single, len] using effects.2.1
        have isHigh : low = false := by
          apply decide_eq_false
          intro small
          exact Nat.not_lt_of_ge high (sampleLow.mpr small)
        refine ⟨⟨_, by simpa [start, single, len] using
          measure_single_leaf_prefix s pc one (len ▸ lenWord), ?_⟩, ?_, ?_⟩
        · rw [len, isHigh]
          exact measure_leaf_single_event_blocks s pc point dataAddr one (len ▸ lenWord) offWord
        · simpa [start, single, len, pc, BitVec.add_assoc] using effects.1
        · rw [length]
          exact Nat.mod_eq_of_lt lenWord.1
      · have effects := measure_leaf_multiple s one lenWord len
        have length : start.reg 7#5 = BitVec.ofNat 64 bytesLen := by simpa [start, single, len] using effects.2.1
        refine ⟨⟨_, by simpa [start, single, len] using measure_nonsingle_leaf_prefix s pc,
          measure_leaf_multiple_event_blocks s len pc point⟩, ?_, ?_⟩
        · simpa [start, single, len, pc, BitVec.add_assoc] using effects.1
        · rw [length]
          exact Nat.mod_eq_of_lt lenWord.1
    obtain ⟨⟨prefixRows, prior, prefixEvents⟩, atStart, input⟩ := first
    obtain ⟨laterRows, suffix, suffixEvents⟩ := HeaderLoop.leaf.finish_events start atStart
    let sized := HeaderLoop.leaf.addStep (HeaderLoop.leaf.calculate start)
    have joined := prior.append suffix
    have equation : runMeasureLeaf s single low =
        (if sized.pc == s.pc + 0x9a#64 then sized else measureStoreJump.step sized) := by
      simp only [runMeasureLeaf, if_neg special]
      rfl
    have next := (HeaderLoop.leaf.finish_effect start).2.2
    change sized.pc = start.pc + (if wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat
      then 0x7c#64 else 0x1c#64) at next
    rw [input] at next
    change (start.reg HeaderLoop.leaf.payload).toNat = bytesLen at input
    rw [input] at suffixEvents
    have eventsEq : measureLeafEvents row (dataBase + BitVec.ofNat 64 offset) bytesLen low =
        measureLeafPrefixEvents row (dataBase + BitVec.ofNat 64 offset) bytesLen low ++
          (HeaderLoop.leaf.eventSites bytesLen ++
            if wordLimit ≤ prefixSize bytesLen + bytesLen then [] else bareSites [0x6a]) := by
      unfold measureLeafEvents
      change _ ++ (if (single && low) = true then [] else _) = _
      rw [if_neg special]
    change ∃ rows, ControlPath .measure base s rows (runMeasureLeaf s single low) ∧
      blockObservations rows = (measureLeafEvents row (dataBase + BitVec.ofNat 64 offset) bytesLen low).map _
    rw [equation]
    by_cases carry : wordLimit ≤ prefixSize bytesLen + bytesLen
    · have eqPC : sized.pc = s.pc + 0x9a#64 := by
        rw [next, if_pos carry, atStart, pc, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      refine ⟨_, by simpa only [eqPC, beq_self_eq_true, if_true] using joined, ?_⟩
      unfold blockObservations at *
      simp only [eventsEq,
        if_pos carry, List.append_nil, List.map_append, prefixEvents, suffixEvents]
    · have jumpPC : sized.pc = Routine.measure.address base + 0x6a#64 := by
        rw [next, if_neg carry, atStart, BitVec.add_assoc]
        rfl
      have noEqPC : (sized.pc == s.pc + 0x9a#64) = false := by
        rw [jumpPC, pc, BitVec.add_assoc]
        apply decide_eq_false
        intro h
        have subtracted := congrArg (· - Routine.measure.address base) h
        have offsets : (0x6a#64 : Addr) = 0xca#64 := by
          simpa only [BitVec.add_comm (Routine.measure.address base), BitVec.add_sub_cancel] using subtracted
        exact (show (0x6a#64 : Addr) ≠ 0xca#64 by decide) offsets
      have jump : ControlPath .measure base sized [(sized,measureStoreJump)] (measureStoreJump.step sized) :=
        .cons jumpPC HeaderLoop.leaf.add_sites.2.2 (.nil _)
      refine ⟨_, by simpa only [noEqPC, if_false] using joined.append jump, ?_⟩
      have oneEvent : blockObservations [(sized,measureStoreJump)] =
          (bareSites [0x6a]).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
        simp [blockObservations, stripEvent, observation, measureStoreJump, MeasureEventSite.atBase, bareSites,
          Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, jumpPC]
      unfold blockObservations at *
      simp only [eventsEq,
        if_neg carry, List.map_append, prefixEvents, suffixEvents, oneEvent, List.append_assoc]

#print axioms measure_leaf_events

end Rlp.RISCV64
