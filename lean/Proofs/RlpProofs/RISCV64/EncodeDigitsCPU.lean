import Models.RISCV64SHA256

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64

def lowerDigits (s : CPU) (shiftReg : Reg) : CPU :=
  (s.advance 2).put shiftReg (s.reg shiftReg + (-8#64))

def beforeDigitStore (s : CPU) (valueReg shiftReg : Reg) : CPU :=
  let lower := lowerDigits s shiftReg
  (lower.advance 4).put 5 (lower.reg valueReg >>> ((lower.reg shiftReg).setWidth 6).toNat)

def afterDigitStore (s : CPU) (valueReg shiftReg : Reg) : CPU :=
  let before := beforeDigitStore s valueReg shiftReg
  (before.advance 4).write (before.mem.write8 (before.reg 10#5 + 0#64) ((before.reg 5).setWidth 8))

def digitPrefixCPU (s : CPU) (valueReg shiftReg : Reg) : CPU :=
  let stored := afterDigitStore s valueReg shiftReg
  (stored.advance 2).put 10#5 (stored.reg 10#5 + 1#64)

theorem encode_srl_byte (value digit : Nat) (valueFits : value < 2^64) (within : digit < 8) :
    ((BitVec.ofNat 64 value) >>> ((BitVec.ofNat 64 (8 * digit)).setWidth 6).toNat).setWidth 8 =
      BitVec.ofNat 8 (value / 256^digit) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have sh : 8 * digit < 64 := by omega
  rw [Nat.mod_eq_of_lt valueFits, Nat.mod_eq_of_lt (by omega : 8 * digit < 2^64),
    Nat.mod_eq_of_lt (show 8 * digit < 2^6 from sh), Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem put_unchanged (s : CPU) {dest read : Reg} (different : read ≠ dest) (v : Addr) :
    (s.put dest v).reg read = s.reg read := by
  by_cases zero : read = 0
  · simp only [zero, reg_zero]
  · simp only [reg_put, if_neg zero, if_neg different]

private theorem put_written (s : CPU) {r : Reg} (nz : r ≠ 0) (v : Addr) :
    (s.put r v).reg r = v := by simp only [reg_put, if_neg nz, if_true]

theorem digitPrefixCPU_pc (s : CPU) (valueReg shiftReg : Reg) :
    (digitPrefixCPU s valueReg shiftReg).pc = s.pc + 12#64 := by
  change s.pc + 2#64 + 4#64 + 4#64 + 2#64 = _
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl

set_option maxRecDepth 2000
set_option maxHeartbeats 65000

private theorem lower_amount (s : CPU) {shiftReg : Reg} {index : Nat}
    (shiftNZ : shiftReg ≠ 0) (shiftWord : s.reg shiftReg = BitVec.ofNat 64 (8*(index+1))) :
    (lowerDigits s shiftReg).reg shiftReg = BitVec.ofNat 64 (8 * index) := by
  change ((s.advance 2).put shiftReg (s.reg shiftReg + (-8#64))).reg shiftReg = _
  rw [put_written _ shiftNZ, shiftWord, show 8 * (index+1) = 8 * index + 8 by omega,
    BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

#print axioms lower_amount

private theorem lower_preserves (s : CPU) {shiftReg r : Reg} (different : r ≠ shiftReg) :
    (lowerDigits s shiftReg).reg r = s.reg r :=
  (put_unchanged _ different _).trans (reg_advance s _ r)

#print axioms lower_preserves

private theorem source_preserves (s : CPU) (valueReg shiftReg : Reg) {r : Reg} (different : r ≠ 5) :
    (beforeDigitStore s valueReg shiftReg).reg r = (lowerDigits s shiftReg).reg r :=
  (put_unchanged _ different _).trans (reg_advance (lowerDigits s shiftReg) _ r)

#print axioms source_preserves

private theorem source_selected (s : CPU) {valueReg shiftReg : Reg} {value index : Nat}
    (shiftNZ : shiftReg ≠ 0) (valueShift : valueReg ≠ shiftReg)
    (valueWord : s.reg valueReg = BitVec.ofNat 64 value)
    (shiftWord : s.reg shiftReg = BitVec.ofNat 64 (8*(index+1))) :
    (beforeDigitStore s valueReg shiftReg).reg 5 = BitVec.ofNat 64 value >>>
      ((BitVec.ofNat 64 (8 * index)).setWidth 6).toNat := by
  unfold beforeDigitStore
  simp only [put_written _ (show (5 : Reg) ≠ 0 by decide)]
  rw [lower_preserves s valueShift, valueWord, lower_amount s shiftNZ shiftWord]

#print axioms source_selected

private theorem digit_prefix_keeps (s : CPU) (valueReg shiftReg : Reg) {r : Reg} (apart : r ≠ 10#5) :
    (digitPrefixCPU s valueReg shiftReg).reg r = (beforeDigitStore s valueReg shiftReg).reg r := by
  simp only [digitPrefixCPU, put_unchanged _ apart, reg_advance]
  simp only [afterDigitStore, reg_write, reg_advance]

#print axioms digit_prefix_keeps

private theorem digit_prefix_cursor (s : CPU) (valueReg : Reg) {shiftReg : Reg}
    (shiftDest : shiftReg ≠ 10#5) :
    (digitPrefixCPU s valueReg shiftReg).reg 10#5 = s.reg 10#5 + 1#64 := by
  have atSource : (beforeDigitStore s valueReg shiftReg).reg 10#5 = s.reg 10#5 :=
    (source_preserves s valueReg shiftReg (by decide)).trans (lower_preserves s (Ne.symm shiftDest))
  simp only [digitPrefixCPU, put_written _ (show (10#5 : Reg) ≠ 0 by decide),
    afterDigitStore, reg_write, reg_advance]
  exact congrArg (· + 1#64) atSource

#print axioms digit_prefix_cursor

private theorem digit_prefix_store (s : CPU) {valueReg shiftReg : Reg} {value index : Nat}
    (shiftNZ : shiftReg ≠ 0) (shiftDest : shiftReg ≠ 10#5) (valueShift : valueReg ≠ shiftReg)
    (small : index < 8) (valueFits : value < 2^64)
    (valueWord : s.reg valueReg = BitVec.ofNat 64 value)
    (shiftWord : s.reg shiftReg = BitVec.ofNat 64 (8*(index+1))) :
    (digitPrefixCPU s valueReg shiftReg).mem =
      s.mem.write8 (s.reg 10#5) (BitVec.ofNat 8 (value / 256^index)) := by
  let source := beforeDigitStore s valueReg shiftReg
  have atSource : source.reg 10#5 = s.reg 10#5 :=
    (source_preserves s valueReg shiftReg (by decide)).trans (lower_preserves s (Ne.symm shiftDest))
  have selected := source_selected s shiftNZ valueShift valueWord shiftWord
  have digit : (source.reg 5).setWidth 8 = BitVec.ofNat 8 (value / 256^index) :=
    (congrArg (fun b : Addr => b.setWidth 8) selected).trans (encode_srl_byte value index valueFits small)
  simp only [digitPrefixCPU, memory_put, memory_advance, afterDigitStore, memory_write]
  have sameMem : source.mem = s.mem := by
    simp only [source,beforeDigitStore,lowerDigits,memory_put,memory_advance]
  rw [← sameMem]
  rw [BitVec.add_zero, atSource, digit]

#print axioms digit_prefix_store

/-- The cursor and shift register advance while the original value remains
live and the selected big-endian digit is written. -/
theorem digitPrefixCPU_effect (s : CPU) {valueReg shiftReg : Reg} {value index : Nat}
    (shiftNZ : shiftReg ≠ 0) (shiftWork : shiftReg ≠ 5) (shiftDest : shiftReg ≠ 10#5)
    (valueShift : valueReg ≠ shiftReg) (valueWork : valueReg ≠ 5) (valueDest : valueReg ≠ 10#5)
    (small : index < 8) (valueFits : value < 2^64)
    (valueWord : s.reg valueReg = BitVec.ofNat 64 value)
    (shiftWord : s.reg shiftReg = BitVec.ofNat 64 (8*(index+1))) :
    let out := digitPrefixCPU s valueReg shiftReg
    out.reg shiftReg = BitVec.ofNat 64 (8 * index) ∧
      out.reg valueReg = s.reg valueReg ∧ out.reg 10#5 = s.reg 10#5 + 1#64 ∧
      out.mem = s.mem.write8 (s.reg 10#5) (BitVec.ofNat 8 (value / 256^index)) :=
  ⟨(digit_prefix_keeps s valueReg shiftReg shiftDest).trans
      ((source_preserves s valueReg shiftReg shiftWork).trans (lower_amount s shiftNZ shiftWord)),
    (digit_prefix_keeps s valueReg shiftReg valueDest).trans
      ((source_preserves s valueReg shiftReg valueWork).trans (lower_preserves s valueShift)),
    digit_prefix_cursor s valueReg shiftDest,
    digit_prefix_store s shiftNZ shiftDest valueShift small valueFits valueWord shiftWord⟩

#print axioms digitPrefixCPU_effect

end Rlp.RISCV64
