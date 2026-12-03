import RlpProofs.X86_64.MeasureLoop
import RlpProofs.ChildSum
import RlpProofs.X86_64.MeasureTraceShape

namespace Rlp.X86_64

open X86 Rlp.Layout

private def childWord : Ea := { base := some .rdx, index := some .rcx, scale := .s8 }
private def addChild : Form := .binary .add .q (.reg .rdi) (.mem childWord)

def measureChildSlot (state : Cpu) : Val := state.regs.get .rdx + state.regs.get .rcx * 8

private def childAccumulated (base : Val) (state : Cpu) (size : Val) : Cpu :=
  { state with
    regs := state.regs.set .rdi (state.regs.get .rdi + size)
    flags := Flags.add .q (state.regs.get .rdi) size state.flags
    rip := base + 0x317 }

set_option maxRecDepth 10000 in
/-- Reads the measured child length through the actual scaled scratch address.
The retirement sets the x86 overflow carry used by the following branch. -/
theorem measure_child_add_loaded {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + 0x313) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (fetch : allowed ⟨.fetch, base + 0x313, 4⟩ = true)
    (read : allowed ⟨.read, measureChildSlot state, 8⟩ = true)
    {length : Nat} (word : WordAt state.mem.read (measureChildSlot state) 0 length) :
    stepLoaded base allowed state =
      some (addChild, ⟨state.rip, state.regs.get .rsp, 4,
        [⟨.fetch, state.rip, 4⟩, ⟨.read, measureChildSlot state, 8⟩], []⟩,
        childAccumulated base state (BitVec.ofNat 64 length)) := by
  have address (next : Val) : childWord.addr state next = measureChildSlot state := by
    simp [childWord, measureChildSlot, Ea.addr, Ea.offset, Scale.toVal]
  have operand : state.mem.readSize .q (measureChildSlot state) = BitVec.ofNat 64 length := by
    simpa only [BitVec.add_zero] using read_word_at word
  have sem : X86.step ⟨addChild.operation, 4⟩ state =
      childAccumulated base state (BitVec.ofNat 64 length) := by
    simp [addChild, Form.operation, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem,
      Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.getReg, Flags.addResult,
      wellFormed2, Operand.isMem, childWord, Ea.addr, Ea.offset, Scale.toVal,
      childAccumulated, pc, BitVec.add_assoc]
    change state.mem.readSize .q (state.regs.get .rdx + state.regs.get .rcx * 8#64) = _ at operand
    rw [operand]
    exact ⟨rfl, rfl⟩
  have grant : (observation addChild 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ &&
      (allowed ⟨.read, childWord.addr state (state.rip + 4), 8⟩ && true)) = true
    rw [pc, address, fetch, read]
    rfl
  have actual := stepLoaded_of_image image pc
    (show imageDecode 0x313 = some (addChild, 4) by decide +kernel)
    live grant (by rw [sem]; exact live)
  rw [actual, sem]
  have observationEq : observation addChild 4 state = ⟨state.rip, state.regs.get .rsp, 4,
      [⟨.fetch, state.rip, 4⟩, ⟨.read, measureChildSlot state, 8⟩], []⟩ := by
    change Event.mk _ _ _ [_, ⟨.read, childWord.addr state (state.rip + 4), 8⟩] [] = _
    rw [address]
  rw [observationEq]

/-- The carry from the measured-child addition is exactly unsigned u64
overflow, including when separate records alias their payload span. -/
theorem child_accumulated_carry (base : Val) (state : Cpu) (length : Nat)
    (representable : length < 2 ^ 64) :
    (childAccumulated base state (BitVec.ofNat 64 length)).flags.cf =
      decide (2 ^ 64 ≤ (state.regs.get .rdi).toNat + length) := by
  simp only [childAccumulated, Flags.add, Flags.addCF, Size.bits, Value.uval, Value.trunc_q,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable]

/-- For a fitting tree, one machine child addition preserves the pure
sum of processed plus unprocessed children and clears the overflow carry. -/
theorem measure_child_progress (base : Val) (state : Cpu) (records : Array Rlp.Reference.Record)
    (data : ByteArray) {cursor stop acc total : Nat}
    (more : cursor < stop) (span : 0 < (Rlp.Reference.recordAt records cursor).items)
    (accumulator : (state.regs.get .rdi).toNat = acc)
    (remaining : acc + Rlp.Reference.childSum records data cursor stop = total)
    (fits : total < Rlp.Reference.wordLimit) :
    let length := Rlp.Reference.subtreeLength records data cursor
    let next := childAccumulated base state (BitVec.ofNat 64 length)
    next.flags.cf = false ∧
      (next.regs.get .rdi).toNat +
        Rlp.Reference.childSum records data (cursor + (Rlp.Reference.recordAt records cursor).items) stop =
        total := by
  let length := Rlp.Reference.subtreeLength records data cursor
  obtain ⟨stepFits, eq⟩ := Rlp.Reference.child_add_fits data more span remaining fits
  change acc + length < 2 ^ 64 at stepFits
  have word : length < 2 ^ 64 := by omega
  have num : (BitVec.ofNat 64 length).toNat = length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt word
  have carry : (childAccumulated base state (BitVec.ofNat 64 length)).flags.cf = false := by
    rw [child_accumulated_carry base state length word, accumulator, decide_eq_false_iff_not]
    omega
  refine ⟨carry, ?_⟩
  change ((state.regs.set .rdi (state.regs.get .rdi + BitVec.ofNat 64 length)).get .rdi).toNat + _ = _
  rw [Regs.get_set_same, BitVec.toNat_add, accumulator, num, Nat.mod_eq_of_lt stepFits]
  exact eq

set_option maxRecDepth 10000 in
/-- A child accumulation carry reaches the loaded length-overflow return.
The three instructions report status seven before any scratch store. -/
theorem measure_child_overflow {base : Val} {state : Cpu} {allowed : Access → Bool}
    (tick : Nat) (pc : state.rip = base + 0x317)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (carry : state.flags.cf = true) (branchTarget : canonical (base + 0x357) = true)
    (returnTarget : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (branchGrant : allowed ⟨.fetch, base + 0x317, 2⟩ = true)
    (statusGrant : allowed ⟨.fetch, base + 0x357, 5⟩ = true)
    (returnGrant : allowed ⟨.fetch, base + 0x35c, 1⟩ = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true) :
    ∃ out trace, runUntilReturn base allowed sequential 3 0 tick state = some (out, trace) ∧
      out.regs.get .rax = 7 ∧ out.rip = state.mem.readSize .q (state.regs.get .rsp) ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.mem = state.mem ∧
      out.ms = none ∧ trace.length = 3 ∧
      traceReads trace = (Access.mk .read (state.regs.get .rsp) 8).addresses ∧
      traceShape trace = traceMark base 0x317 2 :: measureExitShape base (state.regs.get .rsp) 0x357 5 := by
  let branch : Form := .branch .b 0x3e
  let destination : Cpu := { state with rip := base + 0x357 }
  have safe : Cc.b.eval state.flags = true →
      canonical (state.rip + BitVec.ofNat 64 2 + 0x3e) = true := by
    intro _
    simpa [pc, BitVec.add_assoc] using branchTarget
  have sem : X86.step ⟨branch.operation, 2⟩ state = destination := by
    change X86.step ⟨.jcc .b 0x3e, 2⟩ state = _
    rw [step_jcc .b 0x3e live safe]
    simp [destination, pc, Cc.eval, carry, BitVec.add_assoc]
  have step := stepLoaded_of_image image pc
    (show imageDecode 0x317 = some (branch, 2) by decide +kernel) live
    (allowed := allowed) (by
      change (allowed ⟨.fetch, state.rip, 2⟩ && true) = true
      simpa only [pc, Bool.and_true] using branchGrant)
    (by rw [sem]; exact live)
  rw [sem] at step
  obtain ⟨out, tail, actual, length, rip, rax, sp, mem, running, observedReads, exitShape⟩ :=
    MeasureExit.returns .overflow (state := destination) (tick + 1)
      rfl image live returnTarget statusGrant returnGrant linkGrant
  refine ⟨out, observation branch 2 state :: tail,
    runUntilReturn_prepend step (.inl (by decide)) actual, rax, rip, sp, mem, running, by simp [length], observedReads, ?_⟩
  change (observation branch 2 state).normalized :: traceShape tail = _
  rw [exitShape]
  simp [MeasureExit.offset, MeasureExit.width, destination, Event.normalized, observation, traceMark, pc, branch] <;> rfl

/-- The actual child addition and carry branch return status 7 when a
representable child cannot be added to the running payload length. -/
theorem measure_child_add_overflow {base : Val} {state : Cpu} {allowed : Access → Bool}
    {length : Nat} (tick : Nat) (pc : state.rip = base + 0x313)
    (image : ImageLoaded base state.mem) (live : state.ms = none)
    (word : WordAt state.mem.read (measureChildSlot state) 0 length)
    (overflow : 2 ^ 64 ≤ (state.regs.get .rdi).toNat + length)
    (branchTarget : canonical (base + 0x357) = true)
    (returnTarget : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (addGrant : allowed ⟨.fetch, base + 0x313, 4⟩ = true)
    (readGrant : allowed ⟨.read, measureChildSlot state, 8⟩ = true)
    (branchGrant : allowed ⟨.fetch, base + 0x317, 2⟩ = true)
    (statusGrant : allowed ⟨.fetch, base + 0x357, 5⟩ = true)
    (returnGrant : allowed ⟨.fetch, base + 0x35c, 1⟩ = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true) :
    ∃ out trace, runUntilReturn base allowed sequential 4 0 tick state = some (out, trace) ∧
      out.regs.get .rax = 7 ∧ out.rip = state.mem.readSize .q (state.regs.get .rsp) ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.mem = state.mem ∧
      out.ms = none ∧ trace.length = 4 ∧
      traceReads trace = (Access.mk .read (measureChildSlot state) 8).addresses ++
        (Access.mk .read (state.regs.get .rsp) 8).addresses ∧
      traceShape trace = childAddShape base (measureChildSlot state) ++ measureExitShape base (state.regs.get .rsp) 0x357 5 := by
  let added := childAccumulated base state (BitVec.ofNat 64 length)
  have first := measure_child_add_loaded pc image live addGrant readGrant word
  have carry : added.flags.cf = true := by
    change (childAccumulated base state (BitVec.ofNat 64 length)).flags.cf = true
    rw [child_accumulated_carry base state length word.1, decide_eq_true_eq]
    exact overflow
  have rsp : added.regs.get .rsp = state.regs.get .rsp :=
    Regs.get_set_ne state.regs .rdi .rsp _ (by decide)
  have canonicalLink : canonical (added.mem.readSize .q (added.regs.get .rsp)) = true := by
    rw [rsp]
    exact returnTarget
  have allowLink : allowed ⟨.read, added.regs.get .rsp, 8⟩ = true := by rwa [rsp]
  obtain ⟨out, tail, run, status, rip, sp, mem, running, len, readTrace, addShape⟩ :=
    measure_child_overflow (state := added) (tick + 1) rfl image live carry branchTarget
      canonicalLink branchGrant statusGrant returnGrant allowLink
  refine ⟨out, _ :: tail, runUntilReturn_prepend first (.inl (by decide)) run,
    status, ?_, ?_, mem, running, by simp [len], ?_, ?_⟩
  · simpa only [rsp] using rip
  · simpa only [rsp] using sp
  · change (Access.mk .read (measureChildSlot state) 8).addresses ++ traceReads tail = _
    rw [readTrace, rsp]
  · change ({ pc := state.rip, sp := 0, length := 4, accesses :=
      [⟨.fetch, state.rip, 4⟩, ⟨.read, measureChildSlot state, 8⟩] } : Event) :: traceShape tail = _
    rw [addShape, rsp, pc]
    rfl

set_option maxRecDepth 10000 in
/-- When the accumulated child sum fits a word, the loaded add and carry
branch continue with the native partial sum in RDI. -/
theorem measure_child_continue {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {length : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x313) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (f0 : allowed ⟨.fetch, base + 0x313, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x317, 2⟩ = true)
    (read : allowed ⟨.read, measureChildSlot state, 8⟩ = true)
    (word : WordAt state.mem.read (measureChildSlot state) 0 length)
    (fits : (state.regs.get .rdi).toNat + length < 2 ^ 64)
    (continues : ∀ next : Cpu, next.rip = base + 0x319 → next.mem = state.mem → next.ms = none →
      (next.regs.get .rdi).toNat = (state.regs.get .rdi).toNat + length →
      (∀ r, r ≠ .rdi → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧
      traceReads leading = (Access.mk .read (measureChildSlot state) 8).addresses ∧
      traceShape leading = childAddShape base (measureChildSlot state) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, leading ++ tail) ∧ post out tail := by
  let added := childAccumulated base state (BitVec.ofNat 64 length)
  let branch : Form := .branch .b 0x3e
  let proceeded : Cpu := { added with rip := base + 0x319 }
  have noCarry : added.flags.cf = false := by
    change (childAccumulated base state (BitVec.ofNat 64 length)).flags.cf = false
    rw [child_accumulated_carry base state length word.1, decide_eq_false_iff_not]
    omega
  have safe : Cc.b.eval added.flags = true → canonical (added.rip + BitVec.ofNat 64 2 + 0x3e) = true := by
    change added.flags.cf = true → _
    rw [noCarry]
    intro impossible
    contradiction
  have sem : X86.step ⟨branch.operation, 2⟩ added = proceeded := by
    change X86.step ⟨.jcc .b 0x3e, 2⟩ added = _
    rw [step_jcc .b 0x3e (by exact live) safe]
    have noBranch : Cc.b.eval added.flags = false := noCarry
    rw [noBranch]
    simp [proceeded, added, childAccumulated, BitVec.add_assoc]
  have first := measure_child_add_loaded pc image live f0 read word
  have second := stepLoaded_of_image (state := added) image rfl
    (show imageDecode 0x317 = some (branch, 2) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x317, 2⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem]; exact live)
  rw [sem] at second
  have accumulator : (proceeded.regs.get .rdi).toNat = (state.regs.get .rdi).toNat + length := by
    change ((state.regs.set .rdi (state.regs.get .rdi + BitVec.ofNat 64 length)).get .rdi).toNat = _
    rw [Regs.get_set_same, BitVec.toNat_add, BitVec.toNat_ofNat]
    have wordLength : length < 2 ^ 64 := word.1
    rw [Nat.mod_eq_of_lt wordLength, Nat.mod_eq_of_lt fits]
  have kept (r : GPR) (other : r ≠ .rdi) : proceeded.regs.get r = state.regs.get r :=
    Regs.get_set_ne _ _ _ _ (Ne.symm other)
  obtain ⟨out, tail, later, result⟩ := continues proceeded rfl rfl live accumulator kept
  refine ⟨out, [⟨state.rip, state.regs.get .rsp, 4,
      [⟨.fetch, state.rip, 4⟩, ⟨.read, measureChildSlot state, 8⟩], []⟩,
    observation branch 2 added], tail, rfl, rfl, ?_, ?_, result⟩
  · simp [traceShape, Event.normalized, childAddShape, traceMark, observation, pc, branch, added, childAccumulated] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) later)

end Rlp.X86_64
