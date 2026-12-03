import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86

/-- The two short-form headers use the same LEA, unsigned comparison and
    conditional jump. The displacement is an arbitrary machine word here. -/
def decodeShortRows (off w : Nat) (d jump : Val) : List DecodeRow :=
  [⟨off,w,.address .q .r14 {base := some .rax,disp := d}⟩,
   ⟨off+w,3,.binary .cmp .q (.reg .r14) (.reg .r13)⟩,
   ⟨off+w+3,6,.branch .ae jump⟩]

def decodeShortLength (s : Cpu) (d : Val) : Val := s.regs.get .rax + d

def decodeShortLea (w : Nat) (d : Val) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .r14 (decodeShortLength s d),rip := s.rip+BitVec.ofNat 64 w}

def decodeShortCmp (w : Nat) (d : Val) (s : Cpu) : Cpu :=
  { (decodeShortLea w d s) with
    flags := Flags.sub .q (decodeShortLength s d) (s.regs.get .r13) s.flags
    rip := (s.rip+BitVec.ofNat 64 w)+3#64}

private theorem shortLea_update (off w : Nat) (d : Val) (s : Cpu) :
    (DecodeRow.mk off w (.address .q .r14 {base := some .rax,disp := d})).update s = decodeShortLea w d s := by
  simp [DecodeRow.update,decodeShortLea,decodeShortLength,Ea.offset,Cpu.setReg,Value.writeView,Cpu.setRip]

private theorem shortCmp_update (off w : Nat) (d : Val) (s : Cpu) :
    (DecodeRow.mk off 3 (.binary .cmp .q (.reg .r14) (.reg .r13))).update (decodeShortLea w d s) = decodeShortCmp w d s := by
  simp [DecodeRow.update,decodeShortCmp,decodeShortLea,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip]

theorem decode_short_effect (s : Cpu) (off w : Nat) (d jump : Val) :
    let endPC := s.rip + BitVec.ofNat 64 (w+3+6)
    let t := decodeUpdates s (decodeShortRows off w d jump)
    t.rip = (if s.regs.get .r13 ≤ decodeShortLength s d then endPC+jump else endPC) ∧
    t.mem = s.mem ∧ (∀ r, t.regs.get r = (if r = .r14 then decodeShortLength s d else s.regs.get r)) ∧
    decodeUpdateEvents s (decodeShortRows off w d jump) =
      [stackEvent (s.regs.get .rsp) (traceMark s.rip 0 w []),
       stackEvent (s.regs.get .rsp) (traceMark s.rip w 3 []),
       stackEvent (s.regs.get .rsp) (traceMark s.rip (w+3) 6 [])] := by
  simp only [decodeShortRows,decodeUpdates,decodeUpdateEvents,shortLea_update,shortCmp_update]
  simp only [DecodeRow.update,decode_target_branch,decodeShortCmp,decodeShortLea,decode_cmp_ae,Value.trunc_q,
    decide_eq_true_eq,decode_regs_read,DecodeRow.event,observation,traceMark,stackEvent,decode_bin_access,decoderOperand,
    decode_address_access,decode_branch_access]
  simp [BitVec.ofNat_add,BitVec.add_assoc]

/-- The long-form lead bytes similarly share a signed displacement, a kind
move, and an optional jump to the common length decoder. -/
def decodeLongRows (off : Nat) (disp kind : Val) (branch : Option Val) : List DecodeRow :=
  [⟨off,7,.address .q .r15 {base := some .rax, disp := disp}⟩,
   ⟨off+7,5,.move .d (.reg .rsi) (.imm kind)⟩] ++
    branch.toList.map (fun jump => ⟨off+12,2,.jump jump⟩)

theorem decode_long_effect (s : Cpu) (off : Nat) (disp kind : Val) (branch : Option Val) :
    let t := decodeUpdates s (decodeLongRows off disp kind branch)
    t.rip = (match branch with | none => s.rip + 12 | some jump => s.rip + 14 + jump) ∧
    t.mem = s.mem ∧
    (∀ q, t.regs.get q = (if q = .r15 then s.regs.get .rax + disp
      else if q = .rsi then Value.trunc .d (Value.trunc .d kind) else s.regs.get q)) ∧
    decodeUpdateEvents s (decodeLongRows off disp kind branch) =
      [stackEvent (s.regs.get .rsp) (traceMark s.rip 0 7 []),
       stackEvent (s.regs.get .rsp) (traceMark s.rip 7 5 [])] ++
        branch.toList.map (fun _ => stackEvent (s.regs.get .rsp) (traceMark s.rip 12 2 [])) := by
  cases branch <;>
    simp [decodeLongRows, decodeUpdates, decodeUpdateEvents, DecodeRow.update, DecodeRow.event,
      decode_target_jump, decode_move_access, decoderOperand, decode_address_access, decode_jump_access,
      observation, traceMark, stackEvent, Ea.offset, Cpu.setReg, Cpu.setRip, Cpu.readOperand,
      Cpu.writeOperand, Value.writeView, decode_regs_read, BitVec.add_assoc]
  all_goals intro q; by_cases last : q = .rsi <;> by_cases first : q = .r15 <;> simp_all

end Rlp.X86_64
