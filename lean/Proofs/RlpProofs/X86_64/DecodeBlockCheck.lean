import RlpProofs.X86_64.DecodeEffect

namespace Rlp.X86_64
open X86

def decoderOperand (s : Cpu) (nr : Val) (k : AccessKind) (sz : Size) : Operand → List Access
  | .mem ea => [⟨k,ea.addr s nr,sz.bytes⟩]
  | _ => []

theorem decode_move_access (s : Cpu) (n : Nat) (sz : Size) (dst src : Operand) :
    (Form.move sz dst src).accesses n s =
      decoderOperand s (s.rip+BitVec.ofNat 64 n) .read sz src ++ decoderOperand s (s.rip+BitVec.ofNat 64 n) .write sz dst := rfl

theorem decode_bin_access (s : Cpu) (n : Nat) (k : BinKind) (sz : Size) (dst src : Operand) :
    (Form.binary k sz dst src).accesses n s =
      decoderOperand s (s.rip+BitVec.ofNat 64 n) .read sz dst ++ decoderOperand s (s.rip+BitVec.ofNat 64 n) .read sz src ++
      (if k = .cmp ∨ k = .test then [] else decoderOperand s (s.rip+BitVec.ofNat 64 n) .write sz dst) := rfl

theorem decode_load_access (s : Cpu) (n : Nat) (sz : Size) (dst : GPR) (src : Operand) :
    (Form.zeroByte sz dst src).accesses n s = decoderOperand s (s.rip+BitVec.ofNat 64 n) .read .b src := rfl

theorem decode_read_byte (m : Mem) (a : Val) : m.readSize .b a = (m.read a).zeroExtend 64 := by
  simp [Mem.readSize,Mem.readN,Size.bytes]

theorem decode_byte_trunc8 (b : BitVec 8) : Value.trunc .b (b.zeroExtend 64) = b.zeroExtend 64 := by
  change b.setWidth 64 &&& (BitVec.allOnes 8).setWidth 64 = b.setWidth 64
  rw [← BitVec.setWidth_and, BitVec.and_allOnes]

theorem decode_byte_trunc32 (b : BitVec 8) : Value.trunc .d (b.zeroExtend 64) = b.zeroExtend 64 := by
  have widened : (b.setWidth 32).setWidth 64 = b.setWidth 64 := BitVec.setWidth_setWidth (by decide)
  change b.setWidth 64 &&& (BitVec.allOnes 32).setWidth 64 = b.setWidth 64
  rw [← widened, ← BitVec.setWidth_and, BitVec.and_allOnes]

theorem decode_uval_le (sz : Size) (a b : Val) :
    Value.uval sz a ≤ Value.uval sz b ↔ Value.trunc sz a ≤ Value.trunc sz b := Iff.rfl

theorem decode_uval_lt (sz : Size) (a b : Val) :
    Value.uval sz a < Value.uval sz b ↔ Value.trunc sz a < Value.trunc sz b := Iff.rfl

theorem decode_sub_carry (a b : Val) (f : Flags) : (Flags.sub .q a b f).cf = decide (a < b) := by
  simp [Flags.sub,Flags.subCF,Value.uval,BitVec.lt_def]

theorem decode_target_branch (s : Cpu) (n : Nat) (cc : Cc) (d : Val) :
    targetRip s n (.branch cc d) = (if cc.eval s.flags then s.rip+BitVec.ofNat 64 n+d else s.rip+BitVec.ofNat 64 n) := rfl

theorem decode_target_jump (s : Cpu) (n : Nat) (d : Val) :
    targetRip s n (.jump d) = s.rip+BitVec.ofNat 64 n+d := rfl

theorem decode_set_reg (s : Cpu) (sz : Size) (r : GPR) (v : Val) :
    (s.setReg sz r v).regs = s.regs.set r (Value.writeView sz (s.regs.get r) v) := rfl

theorem decode_word_store (s : Cpu) (sz : Size) (a v : Val) :
    (s.writeMem sz a v).mem = s.mem.writeSize sz a v := rfl

theorem decode_regs_read (rs : Regs) (d r : GPR) (v : Val) :
    (rs.set d v).get r = (if r = d then v else rs.get r) := by
  by_cases h : r = d
  · subst r; simp
  · simp [h,Ne.symm h]

theorem decode_address_access (s : Cpu) (n : Nat) (sz : Size) (dst : GPR) (ea : Ea) :
    (Form.address sz dst ea).accesses n s = [] := rfl
theorem decode_branch_access (s : Cpu) (n : Nat) (cc : Cc) (d : Val) :
    (Form.branch cc d).accesses n s = [] := rfl
theorem decode_jump_access (s : Cpu) (n : Nat) (d : Val) :
    (Form.jump d).accesses n s = [] := rfl
theorem decode_shift_access (s : Cpu) (n : Nat) (k : ShiftKind) (sz : Size) (r : GPR) (a : ShiftAmt) :
    (Form.shift k sz (.reg r) a).accesses n s = [] := rfl
theorem decode_count_access (s : Cpu) (n : Nat) (inc : Bool) (sz : Size) (r : GPR) :
    (Form.count inc sz (.reg r)).accesses n s = [] := rfl

/-- Normalize only the scalar operations that occur in the linked decoder.
    The upstream execution theorem is separate from this calculation. -/
macro "decode_block_simp" : tactic => `(tactic|
  (simp only [decoderEffect,decoderBlock,decodeUpdates,decodeUpdateEvents,DecodeRow.update,DecodeRow.event,DecodeMark.event]
   all_goals simp [decodeRegValue,decoderOperand,decode_move_access,decode_bin_access,decode_load_access,decode_address_access,
     decode_branch_access,decode_jump_access,decode_shift_access,decode_count_access,observation,traceMark,stackEvent,
     decode_set_reg,decode_regs_read,decode_word_store,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.readMem,
     Ea.offset,Ea.addr,Scale.toVal,Value.writeView,Value.zext,decode_read_byte,decode_byte_trunc8,decode_byte_trunc32,
     Flags.addResult,Flags.subResult,shiftedReg,Flags.shiftCount,decode_target_branch,decode_target_jump,decode_cmp_b,
     decode_cmp_ae,decode_cmp_a,decode_cmp_e,decode_cmp_ne,decode_test_e,decode_test_ne,decode_sub_carry,decode_uval_le,decode_uval_lt,Value.isZero,BitVec.add_assoc]
   all_goals try rfl))

macro "decode_check_block" : tactic => `(tactic|
  (constructor
   case rip => decode_block_simp
   case memory => decode_block_simp
   case registers => intro q; cases q <;> decode_block_simp
   case observed => decode_block_simp
   case carry =>
     intro b hb
     simp [decoderEffect] at hb <;> (subst b; decode_block_simp)))

end Rlp.X86_64
