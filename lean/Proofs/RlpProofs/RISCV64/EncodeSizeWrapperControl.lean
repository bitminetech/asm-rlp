import RlpProofs.RISCV64.EncodeSizeWrapper
import RlpProofs.RISCV64.EncodeSizeStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Reg)
open Rlp.Baseline (Placement Event)
open Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem encode_size_prologue_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base) :
    ControlPath .encodeSize base s (positionRows s encodeSizePrologue) (runEncodeSizePrologue s) := by
  rw [← encode_size_run_prologue]

  apply ControlPath.of_rows encodeSizePrologue (fun row hit => encode_size_wrapper_sites row (List.mem_append_left _ hit))
  intro j bound
  change j < 7 at bound
  interval_cases j <;> simp [encodeSizePrologue, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.store, BitVec.add_assoc]

def encodeSizeEpiloguePrefix : List (Nat × Op) := encodeSizeEpilogue.take 4

def beforeEncodeSizeRet (s : CPU) : CPU := applySites s encodeSizeEpiloguePrefix

theorem encode_size_return_site : Routine.encodeSize.opAt 0x2e = some measureRet := by
  decide +kernel

theorem encode_size_epilogue_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base + 0x26#64) :
    ControlPath .encodeSize base s (positionRows s encodeSizeEpiloguePrefix) (beforeEncodeSizeRet s) ∧
      (beforeEncodeSizeRet s).pc = Routine.encodeSize.address base + 0x2e#64 ∧
      measureRet.step (beforeEncodeSizeRet s) = runEncodeSizeEpilogue s := by
  have indexed : ∀ row ∈ encodeSizeEpiloguePrefix, Routine.encodeSize.opAt row.1 = some row.2 :=
    fun row hit => encode_size_wrapper_sites row (List.mem_append_right _ (List.mem_of_mem_take hit))
  refine ⟨ControlPath.of_rows _ indexed ?_, ?_, rfl⟩
  · intro j bound
    change j < 4 at bound
    interval_cases j <;> simp [encodeSizeEpiloguePrefix, encodeSizeEpilogue, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.load, BitVec.add_assoc]
  · simp [beforeEncodeSizeRet, applySites, encodeSizeEpiloguePrefix, encodeSizeEpilogue, pc, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.load, BitVec.add_assoc]

theorem encode_size_prologue_operands (s : CPU) {c : Call} {p : Placement}
    (valid : p.stack.Valid) (alignment : p.stack.base.toNat % 8 = 0) (bytes : p.stack.bytes = 32)
    (baseSP : s.reg 2#5 - 32#64 = p.stack.base) :
    AuthorizedRows c p (positionRows s encodeSizePrologue) := by
  have baseSP' : s.reg 2#5 + (-32#64) = p.stack.base := by simpa [BitVec.sub_eq_add_neg] using baseSP
  have w0 := stack_write_authorized (c := c) (p := p) valid alignment (off := 0) (by omega) (by decide)
  have w8 := stack_write_authorized (c := c) (p := p) valid alignment (off := 8) (by omega) (by decide)
  have w16 := stack_write_authorized (c := c) (p := p) valid alignment (off := 16) (by omega) (by decide)
  intro row seen operand requested
  simp only [positionRows, encodeSizePrologue, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at requested
  all_goals try (subst operand; exact True.intro)
  all_goals
    rcases requested with rfl | rfl
    · exact True.intro
    · simp only [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, baseSP', Crypto.RISCV64.Width.store,
        Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg, if_pos]
      first | simpa using w0 | simpa using w8 | simpa using w16

theorem encode_size_epilogue_operands (s : CPU) {c : Call} {p : Placement}
    (valid : p.stack.Valid) (alignment : p.stack.base.toNat % 8 = 0) (bytes : p.stack.bytes = 32)
    (baseSP : s.reg 2#5 = p.stack.base) :
    AuthorizedRows c p (positionRows s encodeSizeEpiloguePrefix) := by
  have w0 := stack_read_authorized (c := c) (p := p) valid alignment (off := 0) (by omega) (by decide)
  have w8 := stack_read_authorized (c := c) (p := p) valid alignment (off := 8) (by omega) (by decide)
  have w16 := stack_read_authorized (c := c) (p := p) valid alignment (off := 16) (by omega) (by decide)
  intro row seen operand requested
  simp only [positionRows, encodeSizeEpiloguePrefix, encodeSizeEpilogue, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at requested
  all_goals try (subst operand; exact True.intro)
  all_goals
    rcases requested with rfl | rfl
    · exact True.intro
    · simp only [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, baseSP, Crypto.RISCV64.Width.load,
        Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg, if_pos]
      first | simpa using w0 | simpa using w8 | simpa using w16

private theorem saved_ne_link_or_zero (r : Reg) (saved : r ∈ calleeSaved) :
    r ≠ 1#5 ∧ r ≠ 0#5 := by
  have check : calleeSaved.all (fun j => decide (j ≠ 1#5 ∧ j ≠ 0#5)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check r saved)

theorem encode_size_prologue_preserves (s : CPU) (r : Reg) (kept : r ∈ calleeSaved)
    (r2 : r ≠ 2#5) (r9 : r ≠ 9#5) (r18 : r ≠ 18#5) :
    (runEncodeSizePrologue s).reg r = s.reg r := by
  let setup := applySites s (encodeSizePrologue.take 6)
  have prep : setup.reg r = s.reg r := by
    apply measure_frame_rows
    have touched : (encodeSizePrologue.take 6).all (fun row =>
      (measureWrites row.2).all (fun x => decide (x ∈ ([2#5,9#5,18#5] : List Reg)))) = true := by decide +kernel
    intro row member h
    have one := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp touched row member) r h)
    simp only [List.mem_cons, List.not_mem_nil, or_false, r2, r9, r18] at one
  have jump : runEncodeSizePrologue s = {setup.put 1#5 (setup.pc + 4#64) with pc := setup.pc + (-0xdc#64)} := by
    rw [← encode_size_run_prologue]
    have split : encodeSizePrologue = encodeSizePrologue.take 6 ++ [(12,encodeSizeJal)] := rfl
    conv_lhs => rw [split]
    rw [List.foldl_append]
    rfl
  have no := saved_ne_link_or_zero r kept
  rw [jump]
  change (setup.put 1#5 (setup.pc + 4#64)).reg r = _
  simp [Crypto.RISCV64.reg_put, no.1, no.2, prep]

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
