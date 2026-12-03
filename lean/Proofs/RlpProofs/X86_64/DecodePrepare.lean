import RlpProofs.X86_64.DecodeUpdates
import RlpProofs.X86_64.DecodeFrame
import RlpProofs.ReadableFootprint

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

@[simp] theorem decode_move_word_access (dst : GPR) (ea : Ea) (s : Cpu) (n : Nat) :
    (Form.move .q (.reg dst) (.mem ea)).accesses n s =
      [⟨.read, ea.addr s (s.rip + BitVec.ofNat 64 n), 8⟩] := rfl

@[simp] theorem decode_move_imm_access (sz : Size) (dst : GPR) (imm : Val) (s : Cpu) (n : Nat) :
    (Form.move sz (.reg dst) (.imm imm)).accesses n s = [] := rfl

@[simp] theorem decode_binary_regs_access (kind : BinKind) (sz : Size) (dst src : GPR)
    (s : Cpu) (n : Nat) : (Form.binary kind sz (.reg dst) (.reg src)).accesses n s = [] := by
  cases kind <;> rfl

@[simp] theorem decode_binary_imm_access (kind : BinKind) (sz : Size) (dst : GPR) (imm : Val)
    (s : Cpu) (n : Nat) : (Form.binary kind sz (.reg dst) (.imm imm)).accesses n s = [] := by
  cases kind <;> rfl

@[simp] theorem decode_cmov_reg_access (cc : Cc) (sz : Size) (dst src : GPR) (s : Cpu) (n : Nat) :
    (Form.conditionalMove cc sz dst (.reg src)).accesses n s = [] := rfl

@[simp] theorem decode_shift_reg_access (kind : ShiftKind) (sz : Size) (dst : GPR)
    (amount : ShiftAmt) (s : Cpu) (n : Nat) :
    (Form.shift kind sz (.reg dst) amount).accesses n s = [] := rfl

@[simp] theorem decode_entry_address_access (sz : Size) (dst : GPR) (ea : Ea) (s : Cpu) (n : Nat) :
    (Form.address sz dst ea).accesses n s = [] := rfl

@[simp] theorem decode_entry_branch_access (cc : Cc) (disp : Val) (s : Cpu) (n : Nat) :
    (Form.branch cc disp).accesses n s = [] := rfl

@[simp] theorem decode_entry_jump_access (disp : Val) (s : Cpu) (n : Nat) :
    (Form.jump disp).accesses n s = [] := rfl

@[simp] theorem decode_jump_target (s : Cpu) (width : Nat) (disp : Val) :
    targetRip s width (.jump disp) = s.rip + BitVec.ofNat 64 width + disp := rfl

@[simp] theorem decode_branch_target (s : Cpu) (width : Nat) (cc : Cc) (disp : Val) :
    targetRip s width (.branch cc disp) =
      if cc.eval s.flags then s.rip + BitVec.ofNat 64 width + disp
      else s.rip + BitVec.ofNat 64 width := rfl

def decodeHeaderRows : List DecodeRow :=
  [⟨0xa,4,.move .q (.reg .rdx) (.mem {base := some .rdi, disp := 8})⟩,
   ⟨0xe,3,.binary .add .q (.reg .rdx) (.reg .rdi)⟩,
   ⟨0x11,4,.move .q (.reg .rbx) (.mem {base := some .rdi, disp := 16})⟩,
   ⟨0x15,5,.move .d (.reg .rax) (.imm 2)⟩,
   ⟨0x1a,3,.binary .test .q (.reg .rbx) (.reg .rbx)⟩,
   ⟨0x1d,6,.branch .e 0x249⟩]

def decodeNonemptyRows : List DecodeRow :=
  [⟨0x23,4,.address .q .r9 {base := some .rsi, disp := 24}⟩,
   ⟨0x27,3,.move .q (.reg .r10) (.mem {base := some .rsi})⟩,
   ⟨0x2a,2,.binary .xor .d (.reg .rax) (.reg .rax)⟩,
   ⟨0x2c,4,.binary .sub .q (.reg .r10) (.imm 24)⟩,
   ⟨0x30,4,.conditionalMove .b .q .r10 (.reg .rax)⟩,
   ⟨0x34,4,.shift .shr .q (.reg .r10) (.imm8 5)⟩,
   ⟨0x38,3,.binary .xor .d (.reg .r11) (.reg .r11)⟩,
   ⟨0x3b,2,.binary .xor .d (.reg .rcx) (.reg .rcx)⟩,
   ⟨0x3d,7,.move .q (.reg .rbp) (.imm (-1))⟩,
   ⟨0x44,6,.move .d (.reg .r12) (.imm 1)⟩]

theorem decode_header_rows_checked : decodeHeaderRows.all DecodeRow.checked = true := by decide +kernel

theorem decode_nonempty_rows_checked : decodeNonemptyRows.all DecodeRow.checked = true := by decide +kernel

theorem decode_header_rows_valid : decodeHeaderRows.all DecodeRow.validOperands = true := by decide +kernel

theorem decode_nonempty_rows_valid : decodeNonemptyRows.all DecodeRow.validOperands = true := by decide +kernel

/-- The verified entry blocks consist entirely of non-call, non-return rows. -/
def DecodeRow.continues (row : DecodeRow) : Bool :=
  match row.form with
  | .call _ | .ret => false
  | _ => true

private theorem DecodeRow.continues_depth (row : DecodeRow) (depth : Nat)
    (safe : row.continues = true) :
    row.form ≠ .ret ∧ row.form.depthAfter depth = depth := by
  obtain ⟨off, width, form⟩ := row
  cases form <;> simp only [DecodeRow.continues] at safe <;> try contradiction
  all_goals exact ⟨fun e => Form.noConfusion e, rfl⟩

/-- A link-checked linear prefix, retaining the per-instruction fetch and
data grants for the actual state before that instruction. -/
def decodePrefixReady (base : Val) (allowed : Access → Bool) (s : Cpu) :
    List DecodeRow → Prop
  | [] => True
  | row :: rows =>
    s.rip = base + BitVec.ofNat 64 row.offset ∧
    ImageLoaded base s.mem ∧ (row.event s).accesses.all allowed = true ∧
    decodePrefixReady base allowed (row.update s) rows

theorem decode_prefix_run
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .decode call place authority before)
    {rows : List DecodeRow} {s out : Cpu} {fuel depth tick : Nat} {tail : List Event}
    (cert : rows.all (fun row => row.checked && row.validOperands && row.scalar && row.continues) = true)
    (live : s.ms = none) (ready : decodePrefixReady place.code.base (permits authority) s rows)
    (rest : runUntilReturn place.code.base (permits authority) sequential fuel depth (tick + rows.length)
      (decodeUpdates s rows) = some (out, tail)) :
    runUntilReturn place.code.base (permits authority) sequential
      (fuel + rows.length) depth tick s = some (out, decodeUpdateEvents s rows ++ tail) := by
  induction rows generalizing s tick with
  | nil => exact rest
  | cons row rows ih =>
    obtain ⟨pc, loaded, grants, next⟩ := ready
    rw [List.all_cons, Bool.and_eq_true] at cert
    obtain ⟨fields, restCert⟩ := cert
    simp only [Bool.and_eq_true] at fields
    obtain ⟨⟨⟨checked, valid⟩, scalar⟩, noCall⟩ := fields
    have same := row.after_update live valid
    have nextLive := (row.update_live s scalar).trans live
    have first := row.step entry checked pc loaded live (same.symm ▸ nextLive) grants
    rw [same] at first
    have continuation := ih (tick := tick + 1) restCert nextLive next (by
      have order : tick + 1 + rows.length = tick + (row :: rows).length := by simp; omega
      rw [order]
      exact rest)
    have proper := row.continues_depth depth noCall
    have restDepth : runUntilReturn place.code.base (permits authority) sequential (fuel + rows.length)
        (row.form.depthAfter depth) (tick + 1) (row.update s) = some (out, decodeUpdateEvents (row.update s) rows ++ tail) := by
      rw [proper.2]
      exact continuation
    have run := runUntilReturn_prepend first (.inl proper.1) restDepth
    simpa only [decodeUpdateEvents, List.cons_append, List.length_cons, Nat.add_assoc] using run

theorem decodeUpdates_append (s : Cpu) (rows rest : List DecodeRow) :
    decodeUpdates s (rows ++ rest) = decodeUpdates (decodeUpdates s rows) rest := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih => exact ih (row.update s)

theorem decode_ready_append {base : Val} {allowed : Access → Bool} {s : Cpu}
    {rows rest : List DecodeRow}
    (left : decodePrefixReady base allowed s rows)
    (right : decodePrefixReady base allowed (decodeUpdates s rows) rest) :
    decodePrefixReady base allowed s (rows ++ rest) := by
  induction rows generalizing s with
  | nil => exact right
  | cons row rows ih =>
    exact ⟨left.1, left.2.1, left.2.2.1, ih left.2.2.2 right⟩

end Rlp.X86_64
