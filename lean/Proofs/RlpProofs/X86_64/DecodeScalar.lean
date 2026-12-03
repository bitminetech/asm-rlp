import RlpProofs.X86_64.DecodeWalk

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- The scalar operand updates needed by the decoder. These equations factor
    out the stopped-machine, LOCK and memory-to-memory checks already proved
    for each concrete instruction in the decoder body. -/
def DecodeRow.update (r : DecodeRow) (s : Cpu) : Cpu :=
  let nr := s.rip + BitVec.ofNat 64 r.width
  match r.form with
  | .move sz dst src => (s.writeOperand sz nr dst (s.readOperand sz nr src)).setRip nr
  | .address sz dst ea => (s.setReg sz dst (ea.offset s nr)).setRip nr
  | .zeroByte sz dst src => (s.setReg sz dst (Value.zext .b (s.readOperand .b nr src))).setRip nr
  | .conditionalMove cc sz dst src =>
    (s.setReg sz dst (if cc.eval s.flags then s.readOperand sz nr src else s.getReg sz dst)).setRip nr
  | .binary kind sz dst src =>
    let a := s.readOperand sz nr dst
    let b := s.readOperand sz nr src
    match kind with
    | .cmp => (s.setFlags (Flags.sub sz a b s.flags)).setRip nr
    | .add => ((s.setFlags (Flags.add sz a b s.flags)).writeOperand sz nr dst (Flags.addResult sz a b)).setRip nr
    | .sub => ((s.setFlags (Flags.sub sz a b s.flags)).writeOperand sz nr dst (Flags.subResult sz a b)).setRip nr
    | .test =>
      let (bit,t) := s.undefBit
      (t.setFlags (Flags.logic sz (Value.trunc sz (a &&& b)) bit t.flags)).setRip nr
    | .xor =>
      let (bit,t) := s.undefBit
      let v := Value.trunc sz (a ^^^ b)
      ((t.setFlags (Flags.logic sz v bit t.flags)).writeOperand sz nr dst v).setRip nr
    | _ => r.after s
  | .count true sz dst =>
    let a := s.readOperand sz nr dst
    ((s.setFlags (Flags.inc sz a s.flags)).writeOperand sz nr dst (Flags.addResult sz a 1)).setRip nr
  | .shift kind .q (.reg dst false) (.imm8 imm) =>
    let n := Flags.shiftCount .q imm
    if n = 0 then r.after s else shiftedReg s.rip r.width kind dst n s
  | .jump _ | .branch _ _ => {s with rip := targetRip s r.width r.form}
  | _ => r.after s

def DecodeRow.validOperands (r : DecodeRow) : Bool :=
  !r.form.operation.lockIllegal &&
    match r.form with
    | .move _ dst src | .binary _ _ dst src => wellFormed2 dst src
    | _ => true

theorem decoder_valid_operands (p : DecodePart) :
    (decoderBlock p).all DecodeRow.validOperands = true := by
  cases p <;> decide +kernel

private theorem shift_update (s : Cpu) (width : Nat) (k : ShiftKind) (r : GPR) (imm : BitVec 8)
    (live : s.ms = none) (nz : Flags.shiftCount .q imm ≠ 0) :
    X86.step ⟨.shift k .q (.reg r) (.imm8 imm),width⟩ s = shiftedReg s.rip width k r (Flags.shiftCount .q imm) s := by
  have awake : s.stopped = false := by simp [Cpu.stopped,live]
  cases k <;> simp [X86.step,awake,shiftedReg,nz,Cpu.undefBit,Cpu.getReg,Cpu.setReg,Cpu.setFlags,
    Cpu.writeOperand,Cpu.readOperand,Cpu.setRip] <;> rfl

theorem DecodeRow.after_update {s : Cpu} {r : DecodeRow} (live : s.ms = none) (allowed : r.validOperands = true) :
    r.after s = r.update s := by
  obtain ⟨off,n,form⟩ := r
  have awake : s.stopped = false := by simp [Cpu.stopped,live]
  cases form <;> try rfl
  all_goals simp only [DecodeRow.validOperands,Bool.and_eq_true,Bool.not_eq_true',Form.operation] at allowed
  case move sz dst src =>
    simp only [DecodeRow.after,DecodeRow.update,Form.operation,X86.step,awake,allowed.1,allowed.2,Bool.not_true,
      Bool.false_eq_true,if_false]
  case binary k sz dst src =>
    cases k <;> first | rfl | simp only [DecodeRow.after,DecodeRow.update,Form.operation,X86.step,awake,allowed.1,
      allowed.2,Bool.not_true,Bool.false_eq_true,if_false]
  case address => simp only [DecodeRow.after,DecodeRow.update,Form.operation,X86.step,awake,allowed.1,Bool.false_eq_true,if_false]
  case zeroByte => simp only [DecodeRow.after,DecodeRow.update,Form.operation,X86.step,awake,allowed.1,Bool.false_eq_true,if_false]
  case conditionalMove => simp only [DecodeRow.after,DecodeRow.update,Form.operation,X86.step,awake,allowed.1,Bool.false_eq_true,if_false]
  case count inc sz dst =>
    cases inc <;> simp only [if_true,if_false,Bool.false_eq_true] at allowed <;> first | rfl | simp only [DecodeRow.after,DecodeRow.update,Form.operation,X86.step,awake,allowed.1,Bool.false_eq_true,if_false,if_true]
  case shift k sz dst amt =>
    cases sz <;> cases dst <;> try rfl
    rename_i reg high
    cases high <;> cases amt <;> try rfl
    rename_i imm
    by_cases nil : Flags.shiftCount .q imm = 0
    · simp only [DecodeRow.update,if_pos nil]
    · simpa only [DecodeRow.update,DecodeRow.after,Form.operation,if_neg nil] using shift_update s n k reg imm live nil

end Rlp.X86_64
