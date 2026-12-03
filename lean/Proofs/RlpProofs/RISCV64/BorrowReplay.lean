import RlpProofs.RISCV64.ControlAuthority

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr BorrowAgreement CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Preserves Memory)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Placement Event)

theorem Op.accesses_agree {P : Addr → Prop} {s t : CPU} (op : Op) (same : BorrowAgreement P s t) :
    op.accesses s = op.accesses t := by
  cases op with
  | core inner => exact inner.accesses_agree same
  | shiftRight => simp [Op.accesses, same.pc]

theorem Op.step_agree {P : Addr → Prop} {s t : CPU} (op : Op) (same : BorrowAgreement P s t)
    (inside : ∀ a ∈ op.accesses s, a.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  cases op with
  | core inner => exact inner.step_agrees same inside
  | shiftRight d x y =>
    have reg (r : Crypto.RISCV64.Reg) : s.reg r = t.reg r := by simp [CPU.reg, same.registers]
    exact ⟨by simp [Op.step, same.pc],
      by simp [Op.step, CPU.put, CPU.advance, same.registers, reg], same.memory⟩

theorem observation_agree {P : Addr → Prop} {s t : CPU} (op : Op) (same : BorrowAgreement P s t)
    (halfword : (Access.fetch s.pc 2).Within P) : observation op s = observation op t := by
  have lane (i : Nat) (inside : i < 2) :
      s.mem.read8 (s.pc + BitVec.ofNat 64 i) = t.mem.read8 (s.pc + BitVec.ofNat 64 i) :=
    read8_of_cell _ (same.memory _ (halfword i inside))
  have low : s.mem.read8 s.pc = t.mem.read8 s.pc := by simpa using lane 0 (by decide)
  have high := lane 1 (by decide)
  have bytes : s.mem.read16 s.pc = t.mem.read16 s.pc := by
    simp [Arm64.Memory.read16, low, high]
  have footprints : fetchFootprint s.mem s.pc = fetchFootprint t.mem t.pc := by
    simp only [fetchFootprint]
    rw [← same.pc, bytes]
  have stack : s.reg 2#5 = t.reg 2#5 := by simp [CPU.reg, same.registers]
  have footprints' : fetchFootprint s.mem t.pc = fetchFootprint t.mem t.pc := by
    simpa only [same.pc] using footprints
  simp only [observation, same.pc, footprints', Op.accesses_agree op same, stack]

theorem resumeAgreement {P : Addr → Prop} {advance : Nat → Memory → Memory} (protectedBytes : Preserves P advance)
    {s t : CPU} (same : BorrowAgreement P s t) (tick : Nat) : BorrowAgreement P s (resumedCPU advance tick t) :=
  same.trans ⟨rfl, rfl, fun a held =>
    (overlay_preserves a (protectedBytes tick t.mem.read8 a held)).symm⟩

/-- When the caller preserves the program's borrowed addresses, its external
    schedule does not affect the prepared architectural path or observations. -/
theorem ControlPath.borrowed_return {r : Routine} {p : Placement}
    {s mid : CPU} {rows : List (CPU × Op)} (path : ControlPath r p.code.base s rows mid)
    {P : Addr → Prop} {advance : Nat → Memory → Memory} (protectedBytes : Preserves P advance)
    (safe : ∀ row ∈ rows,
      row.1.pc.toNat % 2 = 0 ∧
      (row.2.accesses row.1).all (Access.permitted row.1.mem) = true ∧
      (∀ a ∈ row.2.accesses row.1, a.Within P) ∧
      (Access.fetch row.1.pc 2).Within P ∧
      atCallerReturn p row.2 (row.2.step row.1) = false)
    {tail : List Event} {out : CPU} {tick : Nat} {t : CPU}
    (related : BorrowAgreement P s t)
    (suffix : ∀ tick' t', BorrowAgreement P mid t' →
      ∃ final, ReturnPath p advance tick' t' tail final ∧ BorrowAgreement P out final) :
    ∃ final, ReturnPath p advance tick t ((rows.map fun row => observation row.2 row.1) ++ tail) final ∧
      BorrowAgreement P out final := by
  induction path generalizing tick t with
  | nil => simpa using suffix tick t related
  | @cons before mid rows off op pc parsed _ ih =>
    obtain ⟨even, allowed, within, halfword, forward⟩ := safe _ List.mem_cons_self
    let live := resumedCPU advance tick t
    have agree : BorrowAgreement P before live := resumeAgreement protectedBytes related tick
    have after := op.step_agree agree within
    have permissions : (op.accesses live).all (Access.permitted live.mem) = true := by
      rw [← op.accesses_agree agree]
      apply List.all_eq_true.mpr
      intro a seen
      rw [← a.permitted_agrees _ _ P agree.memory (within a seen)]
      exact List.all_eq_true.mp allowed a seen
    have ready : Ready p.code.base live op :=
      ⟨⟨r, off, agree.pc.symm.trans pc, parsed⟩, agree.pc ▸ even, permissions⟩
    have proceed : atCallerReturn p op (op.step live) = false := by
      simpa only [atCallerReturn, after.pc] using forward
    obtain ⟨final, rest, correspondence⟩ :=
      ih (fun row inRows => safe row (List.mem_cons_of_mem _ inRows)) after suffix
    refine ⟨final, ?_, correspondence⟩
    simp only [List.map_cons, List.cons_append]
    rw [observation_agree op agree halfword]
    exact .next ready proceed rest

#print axioms ControlPath.borrowed_return

end Rlp.RISCV64
