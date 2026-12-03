import RlpProofs.RISCV64.EncodeSizeWrapper
import RlpProofs.RISCV64.EncodeSizeStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Reg)
open Rlp.Baseline (Placement Event)
open Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 230000

private theorem pc_after_two_byte_sites (rows : List (Nat × Op)) (s : CPU)
    (sequential : ∀ row ∈ rows, ∀ q : CPU, (row.2.step q).pc = q.pc + 2#64) :
    (applySites s rows).pc = s.pc + BitVec.ofNat 64 (2 * rows.length) := by
  induction rows generalizing s with
  | nil =>
    change s.pc = s.pc + BitVec.ofNat 64 0
    exact (BitVec.add_zero _).symm
  | cons row rows ih =>
    change (applySites (row.2.step s) rows).pc =
      s.pc + BitVec.ofNat 64 (2 * (rows.length + 1))
    rw [ih (row.2.step s) (fun j h => sequential j (List.mem_cons_of_mem _ h)),
      sequential row List.mem_cons_self, BitVec.add_assoc]
    rw [show 2 * (rows.length + 1) = 2 + 2 * rows.length by omega, BitVec.ofNat_add]

private theorem prologue_sequential (row : Nat × Op) (inside : row ∈ encodeSizePrologue.take 6) :
    ∀ q : CPU, (row.2.step q).pc = q.pc + 2#64 := by
  intro q
  simp only [encodeSizePrologue, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem encode_size_prologue_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base) :
    ControlPath .encodeSize base s (positionRows s encodeSizePrologue) (runEncodeSizePrologue s) := by
  have lane : ControlPath .encodeSize base s (positionRows s encodeSizePrologue)
      (applySites s encodeSizePrologue) := by
    apply ControlPath.of_rows encodeSizePrologue (fun row hit => encode_size_wrapper_sites row (List.mem_append_left _ hit))
    intro j bound
    have jSmall : j ≤ 6 := by change j < 7 at bound; omega
    have htake : encodeSizePrologue.take j = (encodeSizePrologue.take 6).take j := by
      rw [List.take_take, Nat.min_eq_left jSmall]
    have hlen : (encodeSizePrologue.take j).length = j := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)]
    have steps := pc_after_two_byte_sites (encodeSizePrologue.take j) s
      (fun row hit => prologue_sequential row (List.mem_of_mem_take (htake ▸ hit)))
    have offset : encodeSizePrologue[j].1 = 2 * j := by
      interval_cases j <;> rfl
    change (applySites s (encodeSizePrologue.take j)).pc = _
    rw [steps, hlen, offset, pc]
  exact encode_size_run_prologue s ▸ lane

def encodeSizeEpiloguePrefix : List (Nat × Op) := encodeSizeEpilogue.take 4

def beforeEncodeSizeRet (s : CPU) : CPU := applySites s encodeSizeEpiloguePrefix

theorem encode_size_return_site : Routine.encodeSize.opAt 0x2e = some measureRet := by
  decide +kernel

private theorem epilogue_sequential (row : Nat × Op) (inside : row ∈ encodeSizeEpiloguePrefix) :
    ∀ q : CPU, (row.2.step q).pc = q.pc + 2#64 := by
  intro q
  simp only [encodeSizeEpiloguePrefix, encodeSizeEpilogue, List.take_succ_cons, List.take_zero,
    List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl <;> rfl

theorem encode_size_epilogue_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base + 0x26#64) :
    ControlPath .encodeSize base s (positionRows s encodeSizeEpiloguePrefix) (beforeEncodeSizeRet s) ∧
      (beforeEncodeSizeRet s).pc = Routine.encodeSize.address base + 0x2e#64 ∧
      measureRet.step (beforeEncodeSizeRet s) = runEncodeSizeEpilogue s := by
  have indexed : ∀ row ∈ encodeSizeEpiloguePrefix, Routine.encodeSize.opAt row.1 = some row.2 :=
    fun row hit => encode_size_wrapper_sites row (List.mem_append_right _ (List.mem_of_mem_take hit))
  refine ⟨ControlPath.of_rows _ indexed ?_, ?_, rfl⟩
  · intro j bound
    have hlen : (encodeSizeEpiloguePrefix.take j).length = j := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)]
    have steps := pc_after_two_byte_sites (encodeSizeEpiloguePrefix.take j) s
      (fun row hit => epilogue_sequential row (List.mem_of_mem_take hit))
    have offset : encodeSizeEpiloguePrefix[j].1 = 0x26 + 2 * j := by
      change j < 4 at bound
      interval_cases j <;> rfl
    change (applySites s (encodeSizeEpiloguePrefix.take j)).pc = _
    rw [steps, hlen, offset, pc, BitVec.add_assoc, BitVec.ofNat_add]
  · have steps := pc_after_two_byte_sites encodeSizeEpiloguePrefix s epilogue_sequential
    rw [beforeEncodeSizeRet, steps, pc, BitVec.add_assoc]
    rfl

theorem encode_size_prologue_operands (s : CPU) {c : Call} {p : Placement}
    (valid : p.stack.Valid) (alignment : p.stack.base.toNat % 8 = 0) (bytes : p.stack.bytes = 32)
    (baseSP : s.reg 2#5 - 32#64 = p.stack.base) :
    AuthorizedRows c p (positionRows s encodeSizePrologue) := by
  have baseSP' : s.reg (2 : Reg) + (-32#64) = p.stack.base := by
    change s.reg 2#5 + (-32#64) = _
    rwa [← BitVec.sub_eq_add_neg]
  have nz : (2 : Reg) ≠ 0 := by decide
  have w0 := stack_write_authorized (c := c) (p := p) valid alignment (off := 0) (by omega) (by decide)
  have w8 := stack_write_authorized (c := c) (p := p) valid alignment (off := 8) (by omega) (by decide)
  have w16 := stack_write_authorized (c := c) (p := p) valid alignment (off := 16) (by omega) (by decide)
  intro row seen operand requested
  simp only [positionRows, encodeSizePrologue, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
      List.mem_cons, List.not_mem_nil, or_false] at requested
  all_goals try (subst operand; exact True.intro)
  all_goals
    rcases requested with rfl | rfl
    · exact True.intro
    · simp only [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
        Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg nz,
        if_true, baseSP']
      first | exact w0 | exact w8 | exact w16

theorem encode_size_epilogue_operands (s : CPU) {c : Call} {p : Placement}
    (valid : p.stack.Valid) (alignment : p.stack.base.toNat % 8 = 0) (bytes : p.stack.bytes = 32)
    (baseSP : s.reg 2#5 = p.stack.base) :
    AuthorizedRows c p (positionRows s encodeSizeEpiloguePrefix) := by
  have here : s.reg (2 : Reg) = p.stack.base := baseSP
  have nz : (2 : Reg) ≠ 0 := by decide
  have no1 : (2 : Reg) ≠ 1 := by decide
  have no9 : (2 : Reg) ≠ 9 := by decide
  have no18 : (2 : Reg) ≠ 18 := by decide
  have w0 := stack_read_authorized (c := c) (p := p) valid alignment (off := 0) (by omega) (by decide)
  have w8 := stack_read_authorized (c := c) (p := p) valid alignment (off := 8) (by omega) (by decide)
  have w16 := stack_read_authorized (c := c) (p := p) valid alignment (off := 16) (by omega) (by decide)
  intro row seen operand requested
  simp only [positionRows, encodeSizeEpiloguePrefix, encodeSizeEpilogue, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  all_goals
    simp only [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
      List.mem_cons, List.not_mem_nil, or_false] at requested
  all_goals try (subst operand; exact True.intro)
  all_goals
    rcases requested with rfl | rfl
    · exact True.intro
    · simp only [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
        Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put,
        if_neg nz, if_neg no1, if_neg no9, if_neg no18, here]
      first | exact w0 | exact w8 | exact w16

private theorem saved_ne_link_or_zero (r : Reg) (saved : r ∈ calleeSaved) :
    r ≠ 1#5 ∧ r ≠ 0#5 := by
  have check : calleeSaved.all (fun j => decide (j ≠ 1#5 ∧ j ≠ 0#5)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check r saved)

theorem encode_size_prologue_preserves (s : CPU) (r : Reg) (kept : r ∈ calleeSaved)
    (r2 : r ≠ 2#5) (r9 : r ≠ 9#5) (r18 : r ≠ 18#5) :
    (runEncodeSizePrologue s).reg r = s.reg r := by
  obtain ⟨away, nonzero⟩ := saved_ne_link_or_zero r kept
  change (sizeLinkCPU (sizePrepareCPU s)).reg r = _
  rw [(sizeLinkCPU_effect _).2.1, Crypto.RISCV64.reg_put]
  have nz : r ≠ (0 : Reg) := nonzero
  have noLink : r ≠ (1 : Reg) := away
  rw [if_neg nz, if_neg noLink, sizePrepareCPU_reg s nz]
  have a2 : r ≠ (2 : Reg) := r2
  have a9 : r ≠ (9 : Reg) := r9
  have a18 : r ≠ (18 : Reg) := r18
  rw [if_neg a18, if_neg a9, if_neg a2]

theorem encode_size_epilogue_preserves (s : CPU) (r : Reg) (kept : r ∈ calleeSaved)
    (r2 : r ≠ 2#5) (r9 : r ≠ 9#5) (r18 : r ≠ 18#5) :
    (runEncodeSizeEpilogue s).reg r = s.reg r := by
  apply measure_frame_rows
  have touched : encodeSizeEpilogue.all (fun row =>
    (measureWrites row.2).all (fun x => decide (x ∈ ([1#5,2#5,9#5,18#5] : List Reg)))) = true := by decide +kernel
  intro row member h
  have one := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp touched row member) r h)
  have no := saved_ne_link_or_zero r kept
  simp only [List.mem_cons, List.not_mem_nil, or_false, no.1, r2, r9, r18] at one

#print axioms encode_size_prologue_control
#print axioms encode_size_epilogue_control

end Rlp.RISCV64
