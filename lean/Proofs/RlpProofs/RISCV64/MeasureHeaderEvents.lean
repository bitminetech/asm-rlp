import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Baseline (Event)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

local macro "header_simp_events" : tactic =>
  `(tactic| simp [blockObservations, positionRows, bareSites, MeasureEventSite.atBase, stripEvent,
      observation, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.put, CPU.advance, CPU.write, BitVec.ofNat_add, BitVec.add_assoc])

private theorem header_iteration_events (h : HeaderLoop) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.offset) :
    ∃ rows, ControlPath .measure base s rows (h.iteration s) ∧
      blockObservations rows =
        (bareSites [h.offset,h.offset + 4,h.offset + 6]).map
          (MeasureEventSite.atBase (Routine.measure.address base)) := by
  let ops := [(h.offset, h.shift), (h.offset + 4, h.incr), (h.offset + 6, h.branch)]
  have linked : ∀ row ∈ ops, Routine.measure.opAt row.1 = some row.2 := by
    intro row member
    have shape : row = (h.offset,h.shift) ∨ row = (h.offset + 4,h.incr) ∨ row = (h.offset + 6,h.branch) := by
      simpa [ops] using member
    rcases shape with rfl | rfl | rfl
    · exact h.sites.1
    · exact h.sites.2.1
    · exact h.sites.2.2
  refine ⟨positionRows s ops, ControlPath.of_rows ops linked ?_, ?_⟩
  · intro j bound
    have short : j < 3 := bound
    interval_cases j <;> simp [ops, pc, HeaderLoop.shift, HeaderLoop.incr,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, BitVec.add_assoc, BitVec.ofNat_add]
  · simp only [ops, HeaderLoop.shift, HeaderLoop.incr, HeaderLoop.branch]
    header_simp_events
    simp [pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem replicate_append_one {α : Type} (n : Nat) (a : α) :
    List.replicate (n+1) a = List.append (List.replicate n a) [a] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons a) ih

private theorem header_iterations_events (h : HeaderLoop) (s : CPU) (n : Nat) {base : Addr}
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.offset)
    (nonzero : ∀ j, 0 < j → j < n → s.reg h.word >>> (8 * j) ≠ 0#64) :
    ∃ rows, ControlPath .measure base s rows (h.iterations s n) ∧
      blockObservations rows = ((List.replicate n (bareSites [h.offset,h.offset + 4,h.offset + 6])).flatten).map
        (MeasureEventSite.atBase (Routine.measure.address base)) := by
  induction n with
  | zero => exact ⟨[], .nil _, rfl⟩
  | succ n ih =>
    obtain ⟨rows, previous, before⟩ := ih (fun j pos lt => nonzero j pos (by omega))
    let prior := h.iterations s n
    have effects := h.iterations_effect s n (fun j pos lt => nonzero j pos (by omega))
    have inLoop : prior.pc = s.pc := by
      have priorPC := effects.2.2.1
      change prior.pc = _ at priorPC
      rw [priorPC, if_neg]
      rintro ⟨pos, zero⟩
      exact nonzero n (Nat.pos_of_ne_zero pos) (by omega) zero
    obtain ⟨last, next, after⟩ := header_iteration_events h prior (inLoop.trans pc)
    refine ⟨rows ++ last, previous.append next, ?_⟩
    unfold blockObservations at *
    rw [List.map_append, before, after, ← List.map_append]
    congr 1
    rw [replicate_append_one]
    have flattenAppend (xs ys : List (List MeasureEventSite)) :
        (xs.append ys).flatten = xs.flatten ++ ys.flatten := List.flatten_append
    rw [flattenAppend]
    simp

private theorem header_calculate_events (h : HeaderLoop) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.prepareOffset) :
    ∃ rows, ControlPath .measure base s rows (h.calculate s) ∧
      blockObservations rows = (
        bareSites [h.prepareOffset, h.prepareOffset + 2, h.prepareOffset + 6] ++
          if (s.reg h.payload).toNat < 56 then [] else
            bareSites [h.prepareOffset + 10] ++
              (List.replicate (1 + (s.reg h.payload).toNat.log2 / 8)
                (bareSites [h.offset, h.offset + 4, h.offset + 6])).flatten).map
        (MeasureEventSite.atBase (Routine.measure.address base)) := by
  let prepareRows := [(h.prepareOffset, h.setSize), (h.prepareOffset + 2, h.setLimit), (h.prepareOffset + 6, h.test)]
  have linked : ∀ row ∈ prepareRows, Routine.measure.opAt row.1 = some row.2 := by
    intro row member
    have shape : row = (h.prepareOffset,h.setSize) ∨ row = (h.prepareOffset + 2,h.setLimit) ∨
        row = (h.prepareOffset + 6,h.test) := by simpa [prepareRows] using member
    rcases shape with rfl | rfl | rfl
    · exact h.setup_sites.1
    · exact h.setup_sites.2.1
    · exact h.setup_sites.2.2.1
  have prepared : ControlPath .measure base s (positionRows s prepareRows) (h.prepare s) := by
    apply ControlPath.of_rows prepareRows linked
    intro j bound
    have short : j < 3 := bound
    interval_cases j <;> simp [prepareRows, pc, HeaderLoop.setSize, HeaderLoop.setLimit,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, BitVec.add_assoc, BitVec.ofNat_add]
  have starts : blockObservations (positionRows s prepareRows) =
      (bareSites [h.prepareOffset,h.prepareOffset + 2,h.prepareOffset + 6]).map
        (MeasureEventSite.atBase (Routine.measure.address base)) := by
    simp only [prepareRows, HeaderLoop.setSize, HeaderLoop.setLimit, HeaderLoop.test]
    header_simp_events
    simp [pc, BitVec.ofNat_add, BitVec.add_assoc]
  by_cases short : (s.reg h.payload).toNat < 56
  · exact ⟨_, by simpa [HeaderLoop.calculate, short] using prepared, by simpa [short] using starts⟩
  · let start := h.prepare s
    let copied := h.copy.step start
    obtain ⟨_, _, sample, branch⟩ := h.prepare_effect s
    have copyPC : start.pc = Routine.measure.address base + BitVec.ofNat 64 (h.prepareOffset + 10) := by
      rw [branch, if_neg short, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have first := prepared.append (ControlPath.cons copyPC h.setup_sites.2.2.2 (.nil copied))
    have copiedPC : copied.pc = Routine.measure.address base + BitVec.ofNat 64 h.offset := by
      rw [(h.copy_effect start).2.1, copyPC, BitVec.ofNat_add, BitVec.add_assoc]
      cases h <;> rfl
    have word := (h.copy_effect start).2.2.1.trans sample
    have high : 56 ≤ (copied.reg h.word).toNat := by rw [word]; omega
    obtain ⟨_, _, remains, _⟩ := header_shifts (copied.reg h.word) high
    obtain ⟨loop, path, trace⟩ := header_iterations_events h copied _ copiedPC
      (fun j _ before zero => remains j before (by rw [zero]; rfl))
    rw [word] at path trace
    have whole := first.append path
    refine ⟨(positionRows s prepareRows ++ [(h.prepare s, h.copy)]) ++ loop, ?_, ?_⟩
    · simpa only [HeaderLoop.calculate, if_neg short] using whole
    · have copiedEvents : blockObservations [(h.prepare s, h.copy)] =
          (bareSites [h.prepareOffset + 10]).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
        simp only [HeaderLoop.copy]
        header_simp_events
        simpa only [BitVec.ofNat_add] using copyPC
      unfold blockObservations at *
      simp only [List.map_append, starts, copiedEvents, trace, if_neg short, List.append_assoc]

theorem HeaderLoop.finish_events (h : HeaderLoop) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.prepareOffset) :
    ∃ rows, ControlPath .measure base s rows (h.addStep (h.calculate s)) ∧
      blockObservations rows = (h.eventSites (s.reg h.payload).toNat).map
        (MeasureEventSite.atBase (Routine.measure.address base)) := by
  let next := h.calculate s
  obtain ⟨beforeRows, counted, beforeTrace⟩ := header_calculate_events h s pc
  have nextPC : next.pc = Routine.measure.address base + BitVec.ofNat 64 h.addOffset := by
    rw [(h.calculate_effect s).1, pc, BitVec.add_assoc]
    cases h <;> rfl
  have guardPC : (h.addLength.step next).pc = Routine.measure.address base + BitVec.ofNat 64 (h.addOffset + 2) := by
    change next.pc + 2#64 = _
    rw [nextPC, BitVec.ofNat_add, BitVec.add_assoc]
  let tailRows := [(next, h.addLength), (h.addLength.step next, h.checkCarry)]
  have tail := ControlPath.cons nextPC h.add_sites.1 (ControlPath.cons guardPC h.add_sites.2.1 (.nil _))
  refine ⟨beforeRows ++ tailRows, counted.append tail, ?_⟩
  have memless : blockObservations tailRows =
      (bareSites [h.addOffset, h.addOffset + 2]).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
    have guardOffset : (h.addLength.step next).pc = _ := guardPC
    simp only [tailRows, HeaderLoop.addLength, HeaderLoop.checkCarry]
    header_simp_events
    simp [nextPC, BitVec.ofNat_add, BitVec.add_assoc]
  have offsets : [h.addOffset, h.addOffset + 2] = [h.prepareOffset + 22, h.prepareOffset + 24] := by
    cases h <;> decide
  rw [offsets] at memless
  unfold blockObservations at *
  simp only [List.map_append, beforeTrace, memless, HeaderLoop.eventSites]

#print axioms HeaderLoop.finish_events

end Rlp.RISCV64
