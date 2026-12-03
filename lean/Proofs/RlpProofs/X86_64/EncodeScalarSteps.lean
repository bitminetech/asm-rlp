import RlpProofs.X86_64.EncodeMemorySteps

namespace Rlp.X86_64

open X86

theorem retire_linked_scalar
    {base : Val} {state out : Cpu} {allowed : Access → Bool}
    {off width : Nat} {form : Form}
    (decoded : imageDecode off = some (form, width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem)
    (live : state.ms = none) (retired : out.ms = none)
    (semantics : X86.step ⟨form.operation, width⟩ state = out)
    (noData : form.accesses width state = [])
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (form, observation form width state, out) := by
  have run := stepLoaded_of_image image pc decoded live (allowed := allowed)
    (by
      unfold observation
      rw [noData]
      change (allowed ⟨.fetch, state.rip, width⟩ && true) = true
      simp [fetch])
    (by rw [semantics]; exact retired)
  rwa [semantics] at run

def linkedBranchResult (base : Val) (next yes : Nat) (condition : Bool) (state : Cpu) : Cpu :=
  {state with rip := base + BitVec.ofNat 64 (if condition then yes else next)}

theorem linked_branch
    {base : Val} {state : Cpu} {allowed : Access → Bool}
    {off width yes : Nat} {cc : Cc} {disp : Val} {taken : Bool}
    (decoded : imageDecode off = some (.branch cc disp, width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (test : cc.eval state.flags = taken)
    (target : BitVec.ofNat 64 (off + width) + disp = BitVec.ofNat 64 yes)
    (safe : taken = true → canonical (base + BitVec.ofNat 64 yes) = true)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.branch cc disp, observation (.branch cc disp) width state,
      linkedBranchResult base (off + width) yes taken state) := by
  have endpoint : state.rip + BitVec.ofNat 64 width + disp = base + BitVec.ofNat 64 yes := by
    rw [pc, BitVec.add_assoc base, ← BitVec.ofNat_add, BitVec.add_assoc base, target]
  have sem : X86.step ⟨(Form.branch cc disp).operation, width⟩ state =
      linkedBranchResult base (off + width) yes taken state := by
    change X86.step ⟨.jcc cc disp, width⟩ state = _
    rw [step_jcc cc disp live (by rw [endpoint, test]; exact safe)]
    rw [test, endpoint]
    cases taken <;> simp [linkedBranchResult, pc, BitVec.add_assoc, BitVec.ofNat_add]
  exact retire_linked_scalar decoded pc image live live sem rfl fetch

theorem linked_jump
    {base : Val} {state : Cpu} {allowed : Access → Bool}
    {off width yes : Nat} {disp : Val}
    (decoded : imageDecode off = some (.jump disp, width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (target : BitVec.ofNat 64 (off + width) + disp = BitVec.ofNat 64 yes)
    (safe : canonical (base + BitVec.ofNat 64 yes) = true)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.jump disp, observation (.jump disp) width state,
      {state with rip := base + BitVec.ofNat 64 yes}) := by
  have endpoint : state.rip + BitVec.ofNat 64 width + disp = base + BitVec.ofNat 64 yes := by
    rw [pc, BitVec.add_assoc base, ← BitVec.ofNat_add, BitVec.add_assoc base, target]
  have sem : X86.step ⟨(Form.jump disp).operation, width⟩ state =
      {state with rip := base + BitVec.ofNat 64 yes} := by
    change X86.step ⟨.jmp (.rel disp), width⟩ state = _
    rw [step_jmp_rel disp live (by rwa [endpoint]), endpoint]
  exact retire_linked_scalar decoded pc image live live sem rfl fetch

inductive ImmediateOp where
  | add | sub | cmp

def ImmediateOp.kind : ImmediateOp → BinKind
  | .add => .add
  | .sub => .sub
  | .cmp => .cmp

def ImmediateOp.regs (op : ImmediateOp) (reg : GPR) (rhs : Val) (state : Cpu) : Regs :=
  match op with
  | .add => state.regs.set reg (state.regs.get reg + rhs)
  | .sub => state.regs.set reg (state.regs.get reg - rhs)
  | .cmp => state.regs

def ImmediateOp.flags (op : ImmediateOp) (reg : GPR) (rhs : Val) (state : Cpu) : Flags :=
  match op with
  | .add => Flags.add .q (state.regs.get reg) rhs state.flags
  | .sub | .cmp => Flags.sub .q (state.regs.get reg) rhs state.flags

def immediateState (base : Val) (next : Nat) (op : ImmediateOp) (reg : GPR) (rhs : Val) (state : Cpu) : Cpu :=
  {state with
    regs := op.regs reg rhs state
    flags := op.flags reg rhs state
    rip := base + BitVec.ofNat 64 next}

theorem linked_imm
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat}
    {op : ImmediateOp} {reg : GPR} {rhs : Val}
    (decoded : imageDecode off = some (.binary op.kind .q (.reg reg) (.imm rhs), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.binary op.kind .q (.reg reg) (.imm rhs),
      observation (.binary op.kind .q (.reg reg) (.imm rhs)) width state,
      immediateState base (off + width) op reg rhs state) := by
  apply retire_linked_scalar (out := immediateState base (off + width) op reg rhs state)
    decoded pc image live (by exact live) _ (measure_binary_imm ..) fetch
  have next : state.rip + BitVec.ofNat 64 width = base + BitVec.ofNat 64 (off + width) := by
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  cases op
  case add =>
    change X86.step ⟨.bin .add .q (.reg reg) (.imm rhs), width⟩ state = _
    simp [immediateState, ImmediateOp.regs, ImmediateOp.flags, X86.step, Cpu.stopped, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Flags.addResult, next] <;> rfl
  case sub =>
    change X86.step ⟨.bin .sub .q (.reg reg) (.imm rhs), width⟩ state = _
    rw [step_sub_reg_imm .q reg rhs live]
    simp [immediateState, ImmediateOp.regs, ImmediateOp.flags, Flags.subResult, Cpu.getReg, next] <;> rfl
  case cmp =>
    change X86.step ⟨.bin .cmp .q (.reg reg) (.imm rhs), width⟩ state = _
    rw [step_cmp_reg_imm .q reg rhs live]
    simp [immediateState, ImmediateOp.regs, ImmediateOp.flags, Cpu.getReg, next]

def testedReg (base : Val) (next : Nat) (reg : GPR) (state : Cpu) : Cpu :=
  {state with
    flags := Flags.logic .q (state.regs.get reg) (state.oracle.bits state.oracle.cursor) state.flags
    oracle := {state.oracle with cursor := state.oracle.cursor + 1}
    rip := base + BitVec.ofNat 64 next}

theorem linked_test_reg
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat} {reg : GPR}
    (decoded : imageDecode off = some (.binary .test .q (.reg reg) (.reg reg), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.binary .test .q (.reg reg) (.reg reg),
      observation (.binary .test .q (.reg reg) (.reg reg)) width state,
      testedReg base (off + width) reg state) := by
  apply retire_linked_scalar (out := testedReg base (off + width) reg state)
    decoded pc image live (by exact live) _ (measure_binary_regs ..) fetch
  change X86.step ⟨.bin .test .q (.reg reg) (.reg reg), width⟩ state = _
  rw [step_test_reg_reg .q reg reg live]
  simp [testedReg, pc, Cpu.getReg, BitVec.ofNat_add, BitVec.add_assoc]

theorem tested_reg_eq (base : Val) (next : Nat) (reg : GPR) (state : Cpu) :
    Cc.e.eval (testedReg base next reg state).flags = decide (state.regs.get reg = 0) := by
  simp [testedReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]
  exact Bool.beq_eq_decide_eq _ _

theorem tested_reg_ne (base : Val) (next : Nat) (reg : GPR) (state : Cpu) :
    Cc.ne.eval (testedReg base next reg state).flags = decide (state.regs.get reg ≠ 0) := by
  simp [testedReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]
  exact Bool.beq_eq_decide_eq _ _

theorem immediate_cmp_b (base : Val) (next : Nat) (reg : GPR) (rhs : Val) (state : Cpu) :
    Cc.b.eval (immediateState base next .cmp reg rhs state).flags =
      decide ((state.regs.get reg).toNat < rhs.toNat) := by
  simp [immediateState, ImmediateOp.flags, Cc.eval, Flags.sub, Flags.subCF, Value.uval]

def countState (base : Val) (next : Nat) (inc : Bool) (reg : GPR) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set reg (if inc then state.regs.get reg + 1 else state.regs.get reg - 1)
    flags := if inc then Flags.inc .q (state.regs.get reg) state.flags
      else Flags.dec .q (state.regs.get reg) state.flags
    rip := base + BitVec.ofNat 64 next}

theorem linked_count
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat}
    {inc : Bool} {reg : GPR}
    (decoded : imageDecode off = some (.count inc .q (.reg reg), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.count inc .q (.reg reg),
      observation (.count inc .q (.reg reg)) width state,
      countState base (off + width) inc reg state) := by
  apply retire_linked_scalar (out := countState base (off + width) inc reg state)
    decoded pc image live (by exact live) _ (measure_count_accesses ..) fetch
  have next : state.rip + BitVec.ofNat 64 width = base + BitVec.ofNat 64 (off + width) := by
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  cases inc
  · change X86.step ⟨.un .dec .q (.reg reg), width⟩ state = _
    rw [step_dec_reg .q reg live]
    simp [countState, Cpu.getReg, next, Flags.subResult] <;> rfl
  · change X86.step ⟨.un .inc .q (.reg reg), width⟩ state = _
    rw [step_inc_reg .q reg live]
    simp [countState, Cpu.getReg, next, Flags.addResult] <;> rfl

def linkedRegMove (base : Val) (next : Nat) (dst src : GPR) (state : Cpu) : Cpu :=
  { state with regs := state.regs.set dst (state.regs.get src), rip := base + BitVec.ofNat 64 next }

theorem linked_move_reg {base : Val} {state : Cpu} {allowed : Access → Bool}
    {offset : Nat} {dst src : GPR}
    (decode : imageDecode offset = some (.move .q (.reg dst) (.reg src), 3))
    (pc : state.rip = base + BitVec.ofNat 64 offset)
    (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (allow : allowed ⟨.fetch, state.rip, 3⟩ = true) :
    stepLoaded base allowed state =
      some (.move .q (.reg dst) (.reg src), observation (.move .q (.reg dst) (.reg src)) 3 state,
        linkedRegMove base (offset + 3) dst src state) := by
  have sem : X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ state = linkedRegMove base (offset + 3) dst src state := by
    rw [step_mov_reg_reg .q dst src live]
    simp [linkedRegMove, pc, BitVec.add_assoc, BitVec.ofNat_add, Cpu.getReg] <;> rfl
  have native := stepLoaded_of_image loaded pc decode live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simp [allow])
    (by change (X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ state).ms = none; rw [sem]; exact live)
  change stepLoaded base allowed state = some (_, _, X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ state) at native
  rwa [sem] at native

def cmpRegs (base : Val) (next : Nat) (left right : GPR) (state : Cpu) : Cpu :=
  {state with
    flags := Flags.sub .q (state.regs.get left) (state.regs.get right) state.flags
    rip := base + BitVec.ofNat 64 next}

theorem linked_cmp_regs
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat} {left right : GPR}
    (decoded : imageDecode off = some (.binary .cmp .q (.reg left) (.reg right), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.binary .cmp .q (.reg left) (.reg right),
      observation (.binary .cmp .q (.reg left) (.reg right)) width state, cmpRegs base (off + width) left right state) := by
  apply retire_linked_scalar (out := cmpRegs base (off + width) left right state)
    decoded pc image live (by exact live) _ (measure_binary_regs ..) fetch
  change X86.step ⟨.bin .cmp .q (.reg left) (.reg right), width⟩ state = _
  rw [step_cmp_reg_reg .q left right live]
  simp [cmpRegs, pc, Cpu.getReg, BitVec.ofNat_add, BitVec.add_assoc]

theorem immediate_sub_b (base : Val) (next : Nat) (reg : GPR) (rhs : Val) (state : Cpu) :
    Cc.b.eval (immediateState base next .sub reg rhs state).flags =
      decide ((state.regs.get reg).toNat < rhs.toNat) := by
  simp [immediateState, ImmediateOp.flags, Cc.eval, Flags.sub, Flags.subCF, Value.uval]

theorem cmp_regs_b (base : Val) (next : Nat) (left right : GPR) (state : Cpu) :
    Cc.b.eval (cmpRegs base next left right state).flags =
      decide ((state.regs.get left).toNat < (state.regs.get right).toNat) := by
  simp [cmpRegs, Cc.eval, Flags.sub, Flags.subCF, Value.uval]

def leaReg (base : Val) (endPC : Nat) (size : Size) (reg : GPR) (val : Val) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set reg (Value.writeView size (state.regs.get reg) val)
    rip := base + BitVec.ofNat 64 endPC}

theorem linked_lea
    {base result : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat}
    {size : Size} {dst : GPR} {ea : Ea}
    (decoded : imageDecode off = some (.address size dst ea, width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none) (lock : ea.lock = false)
    (calcAddr : ea.offset state (state.rip + BitVec.ofNat 64 width) = result)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.address size dst ea, observation (.address size dst ea) width state,
      leaReg base (off + width) size dst result state) := by
  apply retire_linked_scalar (out := leaReg base (off + width) size dst result state)
    decoded pc image live (by exact live) _ (measure_address_accesses ..) fetch
  change X86.step ⟨.lea size dst ea, width⟩ state = _
  rw [step_lea size dst ea live lock, calcAddr]
  simp [leaReg, pc, BitVec.add_assoc, BitVec.ofNat_add]

def addedReg (base : Val) (next : Nat) (dst src : GPR) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set dst (state.regs.get dst + state.regs.get src)
    flags := Flags.add .q (state.regs.get dst) (state.regs.get src) state.flags
    rip := base + BitVec.ofNat 64 next}

theorem linked_add_regs
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat} {dst src : GPR}
    (decoded : imageDecode off = some (.binary .add .q (.reg dst) (.reg src), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.binary .add .q (.reg dst) (.reg src),
      observation (.binary .add .q (.reg dst) (.reg src)) width state, addedReg base (off + width) dst src state) := by
  apply retire_linked_scalar (out := addedReg base (off + width) dst src state)
    decoded pc image live (by exact live) _ (measure_binary_regs ..) fetch
  change X86.step ⟨.bin .add .q (.reg dst) (.reg src), width⟩ state = _
  rw [step_add_reg_reg .q dst src live]
  simp [addedReg, Flags.addResult, Cpu.getReg, pc, BitVec.add_assoc, BitVec.ofNat_add]

def zeroedReg (base : Val) (next : Nat) (reg : GPR) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set reg 0
    flags := Flags.logic .d 0 (state.oracle.bits state.oracle.cursor) state.flags
    oracle := {state.oracle with cursor := state.oracle.cursor + 1}
    rip := base + BitVec.ofNat 64 next}

theorem linked_zero_reg
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat} {reg : GPR}
    (decoded : imageDecode off = some (.binary .xor .d (.reg reg) (.reg reg), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.binary .xor .d (.reg reg) (.reg reg),
      observation (.binary .xor .d (.reg reg) (.reg reg)) width state, zeroedReg base (off + width) reg state) := by
  apply retire_linked_scalar (out := zeroedReg base (off + width) reg state)
    decoded pc image live (by exact live) _ (measure_binary_regs ..) fetch
  change X86.step ⟨.bin .xor .d (.reg reg) (.reg reg), width⟩ state = _
  rw [step_xor_reg_reg .d reg reg live]
  simp [zeroedReg, Cpu.getReg, pc, BitVec.add_assoc, BitVec.ofNat_add, Value.trunc, Value.writeView]

def shiftedReg (base : Val) (next : Nat) (kind : ShiftKind) (reg : GPR) (c : Nat)
    (state : Cpu) : Cpu :=
  let old := state.regs.get reg
  let result := match kind with
    | .shl => old <<< c
    | .shr => old >>> c
    | .sar => Value.sar .q old c
  {state with
    regs := state.regs.set reg result
    flags := Flags.shiftFlags kind .q old result c (state.oracle.bits state.oracle.cursor)
      (state.oracle.bits (state.oracle.cursor + 1)) (state.oracle.bits (state.oracle.cursor + 2)) state.flags
    oracle := {state.oracle with cursor := state.oracle.cursor + 3}
    rip := base + BitVec.ofNat 64 next}

theorem linked_shift_imm
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat}
    {kind : ShiftKind} {reg : GPR} {imm : BitVec 8}
    (decoded : imageDecode off = some (.shift kind .q (.reg reg) (.imm8 imm), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (nonzero : Flags.shiftCount .q imm ≠ 0)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.shift kind .q (.reg reg) (.imm8 imm),
      observation (.shift kind .q (.reg reg) (.imm8 imm)) width state,
      shiftedReg base (off + width) kind reg (Flags.shiftCount .q imm) state) := by
  apply retire_linked_scalar (out := shiftedReg base (off + width) kind reg (Flags.shiftCount .q imm) state)
    decoded pc image live (by exact live) _ (measure_shift_accesses ..) fetch
  change X86.step ⟨.shift kind .q (.reg reg) (.imm8 imm), width⟩ state = _
  rw [step_shift_reg_nonzero kind .q reg imm live nonzero]
  cases kind <;> simp [shiftedReg, Cpu.getReg, pc, BitVec.add_assoc, BitVec.ofNat_add]

def comparedWord (base : Val) (next : Nat) (address rhs : Val) (state : Cpu) : Cpu :=
  {state with
    flags := Flags.sub .q (state.mem.readSize .q address) rhs state.flags
    rip := base + BitVec.ofNat 64 next}

theorem linked_cmp_word
    {base address : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat}
    {ea : Ea} {rhs : Val}
    (decoded : imageDecode off = some (.binary .cmp .q (.mem ea) (.imm rhs), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none) (lock : ea.lock = false)
    (effective : ea.addr state (state.rip + BitVec.ofNat 64 width) = address)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true)
    (read : allowed ⟨.read, address, 8⟩ = true) :
    stepLoaded base allowed state = some (.binary .cmp .q (.mem ea) (.imm rhs),
      observation (.binary .cmp .q (.mem ea) (.imm rhs)) width state,
      comparedWord base (off + width) address rhs state) := by
  have sem : X86.step ⟨(Form.binary .cmp .q (.mem ea) (.imm rhs)).operation, width⟩ state =
      comparedWord base (off + width) address rhs state := by
    change X86.step ⟨.bin .cmp .q (.mem ea) (.imm rhs), width⟩ state = _
    rw [step_cmp_mem_imm .q ea rhs live lock, effective]
    simp [comparedWord, pc, BitVec.add_assoc, BitVec.ofNat_add]
  have actual := stepLoaded_of_image image pc decoded live (allowed := allowed)
    (by
      unfold observation
      rw [measure_compare_mem_imm, effective]
      change (allowed ⟨.fetch, state.rip, width⟩ && (allowed ⟨.read, address, 8⟩ && true)) = true
      simp [fetch, read])
    (by rw [sem]; exact live)
  rwa [sem] at actual

private theorem word_diff_zero (x y : Val) : x - y = 0 ↔ x = y := by
  constructor
  · intro eq
    have add := congrArg (· + y) eq
    simpa [BitVec.sub_add_cancel] using add
  · intro eq
    simp [eq]

theorem flags_cmp_ne (x y : Val) (flags : Flags) :
    Cc.ne.eval (Flags.sub .q x y flags) = decide (x ≠ y) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  rw [Bool.beq_eq_decide_eq]
  simp
  exact word_diff_zero x y

def shiftedCl (base : Val) (next : Nat) (state : Cpu) : Cpu :=
  let c := Flags.shiftCount .q ((state.getReg .b .rcx).setWidth 8)
  if c = 0 then {state with rip := base + BitVec.ofNat 64 next}
  else shiftedReg base next .shr .rax c state

theorem linked_shr_cl
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat}
    (decoded : imageDecode off = some (.shift .shr .q (.reg .rax) .cl, width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.shift .shr .q (.reg .rax) .cl,
      observation (.shift .shr .q (.reg .rax) .cl) width state,
      shiftedCl base (off + width) state) := by
  have liveOut : (shiftedCl base (off + width) state).ms = none := by
    simp only [shiftedCl]
    split <;> exact live
  apply retire_linked_scalar (out := shiftedCl base (off + width) state)
    decoded pc image live liveOut _ (measure_shift_accesses ..) fetch
  change X86.step ⟨.shift .shr .q (.reg .rax) .cl, width⟩ state = _
  have next : state.rip + BitVec.ofNat 64 width = base + BitVec.ofNat 64 (off + width) := by
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  have same : state.regs.set .rax (state.regs.get .rax) = state.regs := by
    cases state.regs
    rfl
  simp [X86.step, live, Cpu.stopped, shiftedCl, shiftedReg, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, next, Operand.locked]
  split <;> rename_i counter <;> simp [counter, same, Oracle.draw]

theorem cl_count_of_small (state : Cpu) (limit : (state.regs.get .rcx).toNat < 64) :
    Flags.shiftCount .q ((state.getReg .b .rcx).setWidth 8) = (state.regs.get .rcx).toNat := by
  simp only [Flags.shiftCount, Cpu.getReg, Value.trunc, BitVec.toNat_setWidth, BitVec.toNat_and]
  change (((state.regs.get .rcx).toNat &&& (2^8 - 1)) % 2^8) % 64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
    Nat.mod_eq_of_lt (show (state.regs.get .rcx).toNat < 2^8 by omega), Nat.mod_eq_of_lt limit]

def subtractedReg (base : Val) (next : Nat) (dst src : GPR) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set dst (state.regs.get dst - state.regs.get src)
    flags := Flags.sub .q (state.regs.get dst) (state.regs.get src) state.flags
    rip := base + BitVec.ofNat 64 next}

theorem linked_sub_regs
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat} {dst src : GPR}
    (decoded : imageDecode off = some (.binary .sub .q (.reg dst) (.reg src), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.binary .sub .q (.reg dst) (.reg src),
      observation (.binary .sub .q (.reg dst) (.reg src)) width state, subtractedReg base (off + width) dst src state) := by
  apply retire_linked_scalar (out := subtractedReg base (off + width) dst src state)
    decoded pc image live (by exact live) _ (measure_binary_regs ..) fetch
  change X86.step ⟨.bin .sub .q (.reg dst) (.reg src), width⟩ state = _
  rw [step_sub_reg_reg .q dst src live]
  simp [subtractedReg, Flags.subResult, Cpu.getReg, pc, BitVec.add_assoc, BitVec.ofNat_add]

theorem flags_cmp_eq (x y : Val) (flags : Flags) :
    Cc.e.eval (Flags.sub .q x y flags) = decide (x = y) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  rw [Bool.beq_eq_decide_eq]
  exact congrArg (fun b => b) (by
    by_cases eq : x = y
    · have zero : x - y = 0#64 := (word_diff_zero x y).mpr eq
      simp [zero, eq]
    · have nonzero : x - y ≠ 0#64 := fun h => eq ((word_diff_zero x y).mp h)
      simp [nonzero, eq])

def movedConstant (base : Val) (next : Nat) (size : Size) (reg : GPR) (value : Val) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set reg (Value.writeView size (state.regs.get reg) (Value.trunc size value))
    rip := base + BitVec.ofNat 64 next}

theorem linked_constant
    {base : Val} {state : Cpu} {allowed : Access → Bool} {off width : Nat} {size : Size} {reg : GPR} {val : Val}
    (decoded : imageDecode off = some (.move size (.reg reg) (.imm val), width))
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true) :
    stepLoaded base allowed state = some (.move size (.reg reg) (.imm val),
      observation (.move size (.reg reg) (.imm val)) width state, movedConstant base (off + width) size reg val state) := by
  apply retire_linked_scalar (out := movedConstant base (off + width) size reg val state)
    decoded pc image live (by exact live) _ (measure_move_imm ..) fetch
  change X86.step ⟨.mov size (.reg reg) (.imm val), width⟩ state = _
  rw [step_mov_reg_imm size reg val live]
  simp [movedConstant, pc, BitVec.add_assoc, BitVec.ofNat_add]

end Rlp.X86_64
