import RlpProofs.RISCV64.EncodeFrameSites
import RlpProofs.RISCV64.EncodeSizeStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Rlp.Baseline (Placement)
open Rlp.Layout (Call)

set_option maxRecDepth 32768
set_option maxHeartbeats 950000

def encodeFrameExitPrefix := encodeFrameExit.take 6

theorem encode_frame_enter_operands (s : CPU) {c : Call} {p : Placement}
    (valid : p.stack.Valid) (alignment : p.stack.base.toNat % 8 = 0) (bytes : p.stack.bytes = 48)
    (baseSP : s.reg 2#5 - 48#64 = p.stack.base) :
    AuthorizedRows c p (positionRows s encodeFrameEnter) := by
  have baseSP' : s.reg (2 : Reg) + (-48#64) = p.stack.base := by
    change s.reg 2#5 + (-48#64) = _
    rwa [← BitVec.sub_eq_add_neg]
  have nz : (2 : Reg) ≠ 0 := by decide
  have w0 := stack_write_authorized (c := c) (p := p) valid alignment (off := 0) (by omega) (by decide)
  have w8 := stack_write_authorized (c := c) (p := p) valid alignment (off := 8) (by omega) (by decide)
  have w16 := stack_write_authorized (c := c) (p := p) valid alignment (off := 16) (by omega) (by decide)
  have w24 := stack_write_authorized (c := c) (p := p) valid alignment (off := 24) (by omega) (by decide)
  have w32 := stack_write_authorized (c := c) (p := p) valid alignment (off := 32) (by omega) (by decide)
  intro row seen operand requested
  simp only [positionRows, encodeFrameEnter, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      first | exact w0 | exact w8 | exact w16 | exact w24 | exact w32

theorem encode_frame_exit_operands (s : CPU) {c : Call} {p : Placement}
    (valid : p.stack.Valid) (alignment : p.stack.base.toNat % 8 = 0) (bytes : p.stack.bytes = 48)
    (baseSP : s.reg 2#5 = p.stack.base) :
    AuthorizedRows c p (positionRows s encodeFrameExitPrefix) := by
  have here : s.reg (2 : Reg) = p.stack.base := baseSP
  have nz : (2 : Reg) ≠ 0 := by decide
  have no1 : (2 : Reg) ≠ 1 := by decide
  have no9 : (2 : Reg) ≠ 9 := by decide
  have no18 : (2 : Reg) ≠ 18 := by decide
  have no19 : (2 : Reg) ≠ 19 := by decide
  have no20 : (2 : Reg) ≠ 20 := by decide
  have w0 := stack_read_authorized (c := c) (p := p) valid alignment (off := 0) (by omega) (by decide)
  have w8 := stack_read_authorized (c := c) (p := p) valid alignment (off := 8) (by omega) (by decide)
  have w16 := stack_read_authorized (c := c) (p := p) valid alignment (off := 16) (by omega) (by decide)
  have w24 := stack_read_authorized (c := c) (p := p) valid alignment (off := 24) (by omega) (by decide)
  have w32 := stack_read_authorized (c := c) (p := p) valid alignment (off := 32) (by omega) (by decide)
  intro row seen operand requested
  simp only [positionRows, encodeFrameExitPrefix, encodeFrameExit, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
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
        if_neg nz, if_neg no1, if_neg no9, if_neg no18, if_neg no19, if_neg no20, here]
      first | exact w0 | exact w8 | exact w16 | exact w24 | exact w32

#print axioms encode_frame_enter_operands
#print axioms encode_frame_exit_operands

end Rlp.RISCV64
