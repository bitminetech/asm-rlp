import RlpProofs.RISCV64.ScopedControl
import RlpProofs.RISCV64.MeasurePrefix

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

private def freeScalar : Crypto.RISCV64.Op → Bool
  | .load .. | .store .. => false
  | _ => true

def freeOperand : Op → Bool
  | .core (.core (.core (.scalar i))) => freeScalar i.op
  | _ => false

private theorem free_access {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement}
    (s : CPU) (op : Op) (h : freeOperand op = true) :
    ∀ a ∈ op.accesses s, AccessAuthorized c p a := by
  cases op with
  | shiftRight => cases h
  | core i =>
    cases i with
    | core i =>
      cases i with
      | core i =>
        cases i with
        | scalar i =>
          obtain ⟨inner, width⟩ := i
          cases inner <;> simp [freeOperand, freeScalar, Op.accesses,
            Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at h ⊢
          all_goals exact True.intro
        | _ => all_goals cases h
      | _ => all_goals cases h
    | _ => all_goals cases h

theorem free_rows {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement}
    (rows : List (Nat × Op)) (s : CPU)
    (free : rows.all (fun row => freeOperand row.2) = true) :
    AuthorizedRows c p (positionRows s rows) := by
  induction rows generalizing s with
  | nil => simp [positionRows, AuthorizedRows]
  | cons row rows ih =>
    have flags : (freeOperand row.2 && rows.all (fun row => freeOperand row.2)) = true := free
    obtain ⟨one, more⟩ := Bool.and_eq_true_iff.mp flags
    intro here member
    rcases List.mem_cons.mp member with rfl | rest
    · exact free_access s row.2 one
    · exact ih _ more here rest

private theorem header_iteration_scope {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement} (h : HeaderLoop) (s : CPU)
    (pc : s.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 h.offset) :
    ScopedControl .measure c p s (h.iteration s) 3 := by
  let ops := [(h.offset, h.shift), (h.offset + 4, h.incr), (h.offset + 6, h.branch)]
  have linked : ∀ row ∈ ops, Routine.measure.opAt row.1 = some row.2 := by
    intro row member
    have shape : row = (h.offset,h.shift) ∨ row = (h.offset + 4,h.incr) ∨ row = (h.offset + 6,h.branch) := by
      simpa [ops] using member
    rcases shape with rfl | rfl | rfl
    · exact h.sites.1
    · exact h.sites.2.1
    · exact h.sites.2.2
  refine ⟨_, ControlPath.of_rows ops linked ?_, by change 3 ≤ 3; decide, free_rows ops s ?_⟩
  · intro j bound
    have short : j < 3 := bound
    interval_cases j <;> simp [ops, pc, HeaderLoop.shift, HeaderLoop.incr,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, BitVec.add_assoc, BitVec.ofNat_add]
  · cases h <;> decide

private theorem header_iterations_scope {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement} (h : HeaderLoop) (s : CPU) (n : Nat)
    (pc : s.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 h.offset)
    (nonzero : ∀ j, 0 < j → j < n → s.reg h.word >>> (8 * j) ≠ 0#64) :
    ScopedControl .measure c p s (h.iterations s n) (3 * n) := by
  induction n with
  | zero => exact ⟨[], .nil _, Nat.le_refl _, by simp [AuthorizedRows]⟩
  | succ n ih =>
    have first := ih (fun j pos lt => nonzero j pos (by omega))
    let prior := h.iterations s n
    have effects := h.iterations_effect s n (fun j pos lt => nonzero j pos (by omega))
    have inLoop : prior.pc = s.pc := by
      have priorPC := effects.2.2.1
      change prior.pc = _ at priorPC
      rw [priorPC, if_neg]
      rintro ⟨pos, zero⟩
      exact nonzero n (Nat.pos_of_ne_zero pos) (by omega) zero
    have iter := header_iteration_scope (c := c) h prior (inLoop.trans pc)
    rw [Nat.mul_succ]
    exact first.append iter

theorem HeaderLoop.calculate_scoped {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement} (h : HeaderLoop) (s : CPU)
    (pc : s.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 h.prepareOffset) :
    ScopedControl .measure c p s (h.calculate s) 28 := by
  let prepareRows := [(h.prepareOffset, h.setSize), (h.prepareOffset + 2, h.setLimit), (h.prepareOffset + 6, h.test)]
  have linked : ∀ row ∈ prepareRows, Routine.measure.opAt row.1 = some row.2 := by
    intro row member
    have shape : row = (h.prepareOffset,h.setSize) ∨ row = (h.prepareOffset + 2,h.setLimit) ∨
        row = (h.prepareOffset + 6,h.test) := by simpa [prepareRows] using member
    rcases shape with rfl | rfl | rfl
    · exact h.setup_sites.1
    · exact h.setup_sites.2.1
    · exact h.setup_sites.2.2.1
  have prepared : ControlPath .measure p.code.base s (positionRows s prepareRows) (h.prepare s) := by
    apply ControlPath.of_rows prepareRows linked
    intro j bound
    have short : j < 3 := bound
    interval_cases j <;> simp [prepareRows, pc, HeaderLoop.setSize, HeaderLoop.setLimit,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, BitVec.add_assoc, BitVec.ofNat_add]
  have scope : AuthorizedRows c p (positionRows s prepareRows) :=
    free_rows prepareRows s (by cases h <;> decide)
  by_cases short : (s.reg h.payload).toNat < 56
  · exact ⟨_, by simpa [HeaderLoop.calculate, short] using prepared, by change 3 ≤ 28; decide, scope⟩
  · let start := h.prepare s
    let copied := h.copy.step start
    obtain ⟨_, _, sample, branch⟩ := h.prepare_effect s
    have copyPC : start.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (h.prepareOffset + 10) := by
      rw [branch, if_neg short, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have first := prepared.append (ControlPath.cons copyPC h.setup_sites.2.2.2 (.nil copied))
    have initialScope : AuthorizedRows c p (positionRows s prepareRows ++ [(start, h.copy)]) :=
      scope.append (free_rows [(0,h.copy)] start (by cases h <;> decide))
    have copiedPC : copied.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 h.offset := by
      rw [(h.copy_effect start).2.1, copyPC, BitVec.ofNat_add, BitVec.add_assoc]
      cases h <;> rfl
    have word := (h.copy_effect start).2.2.1.trans sample
    have high : 56 ≤ (copied.reg h.word).toNat := by rw [word]; omega
    obtain ⟨atMost, _, remains, _⟩ := header_shifts (copied.reg h.word) high
    obtain ⟨loop, path, count, data⟩ := header_iterations_scope (c := c) h copied _ copiedPC
      (fun j _ before zero => remains j before (by rw [zero]; rfl))
    rw [word] at path count atMost
    have whole := first.append path
    refine ⟨(positionRows s prepareRows ++ [(h.prepare s, h.copy)]) ++ loop, ?_, ?_, initialScope.append data⟩
    · simpa only [HeaderLoop.calculate, if_neg short] using whole
    · rw [List.length_append]
      change 4 + loop.length ≤ 28
      omega

theorem HeaderLoop.finish_scoped {c : Rlp.Layout.Call} {p : Rlp.Baseline.Placement} (h : HeaderLoop) (s : CPU)
    (pc : s.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 h.prepareOffset) :
    ScopedControl .measure c p s (h.addStep (h.calculate s)) 30 := by
  let next := h.calculate s
  have counted := h.calculate_scoped (c := c) s pc
  have nextPC : next.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 h.addOffset := by
    rw [(h.calculate_effect s).1, pc, BitVec.add_assoc]
    cases h <;> rfl
  have guardPC : (h.addLength.step next).pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (h.addOffset + 2) := by
    change next.pc + 2#64 = _
    rw [nextPC, BitVec.ofNat_add, BitVec.add_assoc]
  have after := ControlPath.cons nextPC h.add_sites.1 (ControlPath.cons guardPC h.add_sites.2.1 (.nil _))
  have tail : ScopedControl .measure c p next (h.addStep next) 2 :=
    ⟨_, after, by change 2 ≤ 2; decide, free_rows [(0,h.addLength),(0,h.checkCarry)] next (by cases h <;> decide)⟩
  exact counted.append tail

#print axioms HeaderLoop.finish_scoped

end Rlp.RISCV64
