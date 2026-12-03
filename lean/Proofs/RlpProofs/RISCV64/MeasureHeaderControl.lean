import RlpProofs.RISCV64.ControlPath
import RlpProofs.RISCV64.MeasurePrefix

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

private theorem header_iteration_control {base : Addr} (h : HeaderLoop) (s : CPU)
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.offset) :
    ∃ rows, ControlPath .measure base s rows (h.iteration s) ∧ rows.length = 3 := by
  let ops := [(h.offset, h.shift), (h.offset + 4, h.incr), (h.offset + 6, h.branch)]
  have linked : ∀ row ∈ ops, Routine.measure.opAt row.1 = some row.2 := by
    intro row member
    have shape : row = (h.offset,h.shift) ∨ row = (h.offset + 4,h.incr) ∨ row = (h.offset + 6,h.branch) := by
      simpa [ops] using member
    rcases shape with rfl | rfl | rfl
    · exact h.sites.1
    · exact h.sites.2.1
    · exact h.sites.2.2
  refine ⟨_, ControlPath.of_rows ops linked ?_, rfl⟩
  intro j bound
  have short : j < 3 := bound
  interval_cases j <;> simp [ops, pc, HeaderLoop.shift, HeaderLoop.incr,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, BitVec.add_assoc, BitVec.ofNat_add]

private theorem header_iterations_control {base : Addr} (h : HeaderLoop) (s : CPU) (n : Nat)
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.offset)
    (nonzero : ∀ j, 0 < j → j < n → s.reg h.word >>> (8 * j) ≠ 0#64) :
    ∃ rows, ControlPath .measure base s rows (h.iterations s n) ∧ rows.length = 3 * n := by
  induction n with
  | zero => exact ⟨[], .nil _, rfl⟩
  | succ n ih =>
    obtain ⟨past, first, count⟩ := ih (fun j pos lt => nonzero j pos (by omega))
    let prior := h.iterations s n
    have effects := h.iterations_effect s n (fun j pos lt => nonzero j pos (by omega))
    have inLoop : prior.pc = s.pc := by
      have priorPC := effects.2.2.1
      change prior.pc = _ at priorPC
      rw [priorPC, if_neg]
      rintro ⟨pos, zero⟩
      exact nonzero n (Nat.pos_of_ne_zero pos) (by omega) zero
    obtain ⟨following, iter, length⟩ := header_iteration_control h prior (inLoop.trans pc)
    refine ⟨past ++ following, first.append iter, ?_⟩
    rw [List.length_append, count, length]
    omega

theorem HeaderLoop.calculate_control {base : Addr} (h : HeaderLoop) (s : CPU)
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 h.prepareOffset) :
    ∃ rows, ControlPath .measure base s rows (h.calculate s) ∧ rows.length ≤ 28 := by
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
  by_cases short : (s.reg h.payload).toNat < 56
  · exact ⟨_, by simpa [HeaderLoop.calculate, short] using prepared, by change 3 ≤ 28; decide⟩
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
    obtain ⟨atMost, _, remains, _⟩ := header_shifts (copied.reg h.word) high
    obtain ⟨loop, path, count⟩ := header_iterations_control h copied _ copiedPC
      (fun j _ before zero => remains j before (by rw [zero]; rfl))
    rw [word] at path count atMost
    have whole := first.append path
    refine ⟨(positionRows s prepareRows ++ [(h.prepare s, h.copy)]) ++ loop, ?_, ?_⟩
    · simpa only [HeaderLoop.calculate, if_neg short] using whole
    · rw [List.length_append, count]
      change 4 + 3 * (1 + (s.reg h.payload).toNat.log2/8) ≤ 28
      omega

#print axioms HeaderLoop.calculate_control

end Rlp.RISCV64
