import RlpProofs.X86_64.EncodeSizeReturn

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private def testStatus : Form := .binary .test .q (.reg .rax) (.reg .rax)
private def skipFailed : Form := .branch .ne 0x15
private def rootAddress : Ea := { base := some .rbx, disp := 8 }
private def readRoot : Form := .move .q (.reg .rcx) (.mem rootAddress)
private def addHeader : Form := .binary .add .q (.reg .rcx) (.imm 24)
private def checkCarry : Form := .branch .b 6

def encodeSizeStatusTrace (base sp : Val) : List Event :=
  [traceMark base 0x371 3, traceMark base 0x374 2].map (stackEvent sp)

def encodeSizeAddTrace (base sp scratch : Val) : List Event :=
  [traceMark base 0x376 4 [⟨.read, scratch + 8, 8⟩], traceMark base 0x37a 4,
    traceMark base 0x37e 2].map (stackEvent sp)

def encodeSizeStoreTrace (base sp output : Val) : List Event :=
  [traceMark base 0x380 4 [⟨.write, output, 8⟩], traceMark base 0x384 2].map (stackEvent sp)

def encodeSizeOverflowEvent (base sp : Val) : Event :=
  stackEvent sp (traceMark base 0x386 5)

set_option maxRecDepth 12000 in
/-- A failed nested measure bypasses the output write and keeps its status.
A successful measure enters the wrapper's actual root-size calculation. -/
theorem encode_size_check_status {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x371) (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (safe : canonical (base + 0x38b) = true)
    (f0 : allowed ⟨.fetch, base + 0x371, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x374, 2⟩ = true)
    (continues : ∀ next : Cpu, next.rip =
      (if state.regs.get .rax = 0 then base + 0x376 else base + 0x38b) →
      next.ms = none → next.mem = state.mem → next.regs = state.regs → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length = 2 ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail ∧
      head = encodeSizeStatusTrace base (state.regs.get .rsp) := by
  let tested : Cpu := { state with
    flags := Flags.logic .q (state.regs.get .rax) (state.oracle.bits state.oracle.cursor) state.flags
    oracle := {state.oracle with cursor := state.oracle.cursor + 1}
    rip := base + 0x374 }
  let next : Cpu := { tested with rip := if state.regs.get .rax = 0 then base + 0x376 else base + 0x38b }
  have test : X86.step ⟨testStatus.operation, 3⟩ state = tested := by
    change X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ state = _
    rw [step_test_reg_reg .q .rax .rax live]
    simp [tested, pc, Cpu.getReg, BitVec.add_assoc]
  have target : tested.rip + BitVec.ofNat 64 2 + 0x15 = base + 0x38b := by
    simp [tested, BitVec.add_assoc]
  have condition : Cc.ne.eval tested.flags = decide (state.regs.get .rax ≠ 0) := by
    simp [tested, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]
    exact Bool.beq_eq_decide_eq _ _
  have branch : X86.step ⟨skipFailed.operation, 2⟩ tested = next := by
    change X86.step ⟨.jcc .ne 0x15, 2⟩ tested = _
    rw [step_jcc .ne 0x15 (by exact live) (fun _ => target.symm ▸ safe), target, condition]
    by_cases zero : state.regs.get .rax = 0 <;> simp [next, tested, zero, BitVec.add_assoc]
  have first := stepLoaded_of_image loaded pc
    (show imageDecode 0x371 = some (testStatus, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using f0)
    (by rw [test]; exact live)
  have second := stepLoaded_of_image (state := tested) loaded rfl
    (show imageDecode 0x374 = some (skipFailed, 2) by decide +kernel) live (allowed := allowed)
    (by exact congrArg (fun b => b && true) f1)
    (by rw [branch]; exact live)
  rw [test] at first
  rw [branch] at second
  obtain ⟨out, tail, run, result⟩ := continues next rfl live rfl rfl rfl
  refine ⟨out, [observation testStatus 3 state, observation skipFailed 2 tested], tail, rfl,
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run), result, ?_⟩
  simp [encodeSizeStatusTrace, stackEvent, traceMark, observation, testStatus, skipFailed,
    tested, pc] <;> rfl


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
/-- The actual root-size load and addition branch to the length-overflow exit
on unsigned carry, before any output bytes can be written. -/
theorem encode_size_add_header {base : Val} {state : Cpu} {allowed : Access → Bool} {root : Nat}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x376) (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (rootLength : WordAt state.mem.read (state.regs.get .rbx) 8 root)
    (safe : canonical (base + 0x386) = true)
    (f0 : allowed ⟨.fetch, base + 0x376, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x37a, 4⟩ = true)
    (f2 : allowed ⟨.fetch, base + 0x37e, 2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rbx + 8, 8⟩ = true)
    (continues : ∀ next : Cpu, next.rip =
      (if wordLimit ≤ root + 24 then base + 0x386 else base + 0x380) →
      next.ms = none → next.mem = state.mem →
      next.regs.get .rcx = BitVec.ofNat 64 (root + 24) →
      (∀ r, r ≠ .rcx → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 3) next = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length = 3 ∧
      runUntilReturn base allowed sequential (fuel + 3) 0 tick state = some (out, head ++ tail) ∧ post out tail ∧
      head = encodeSizeAddTrace base (state.regs.get .rsp) (state.regs.get .rbx) := by
  let word := BitVec.ofNat 64 root
  let first : Cpu := { state with regs := state.regs.set .rcx word, rip := base + 0x37a }
  let second : Cpu := { state with
    regs := state.regs.set .rcx (BitVec.ofNat 64 (root + 24))
    flags := Flags.add .q word 24 state.flags
    rip := base + 0x37e }
  let next : Cpu := { second with rip := if wordLimit ≤ root + 24 then base + 0x386 else base + 0x380 }
  have address (next : Val) : rootAddress.addr state next = state.regs.get .rbx + 8 := by
    simp [rootAddress, Ea.addr, Ea.offset]
  have sem0 : X86.step ⟨readRoot.operation, 4⟩ state = first := by
    change X86.step ⟨.mov .q (.reg .rcx) (.mem rootAddress), 4⟩ state = _
    have readWord : state.mem.readSize .q (state.regs.get .rbx + (8 : Val)) = word := read_word_at rootLength
    rw [step_mov_reg_mem .q .rcx rootAddress live rfl, address, readWord]
    simp [first, word, pc, BitVec.add_assoc]
  have sem1 : X86.step ⟨addHeader.operation, 4⟩ first = second := by
    simp [addHeader, Form.operation, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.addResult,
      first, second, word, BitVec.add_assoc, BitVec.ofNat_add] <;> rfl
  have carry : Cc.b.eval second.flags = decide (wordLimit ≤ root + 24) := by
    have fits : root < 2 ^ 64 := rootLength.1
    simp [Cc.eval, second, word, Flags.add, Flags.addCF, Value.uval, Size.bits, wordLimit,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have target : second.rip + BitVec.ofNat 64 2 + 6 = base + 0x386 := by simp [second, BitVec.add_assoc]
  have sem2 : X86.step ⟨checkCarry.operation, 2⟩ second = next := by
    change X86.step ⟨.jcc .b 6, 2⟩ second = _
    rw [step_jcc .b 6 (by exact live) (fun _ => target.symm ▸ safe), target, carry]
    by_cases oversized : wordLimit ≤ root + 24 <;> simp [next, second, oversized, BitVec.add_assoc]
  have stage0 := stepLoaded_of_image loaded pc
    (show imageDecode 0x376 = some (readRoot, 4) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 4⟩ && (allowed ⟨.read, rootAddress.addr state _, 8⟩ && true)) = true
      rw [pc, f0, address, read]
      rfl)
    (by rw [sem0]; exact live)
  have stage1 := stepLoaded_of_image (state := first) loaded rfl
    (show imageDecode 0x37a = some (addHeader, 4) by decide +kernel) live (allowed := allowed)
    (by exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  have stage2 := stepLoaded_of_image (state := second) loaded rfl
    (show imageDecode 0x37e = some (checkCarry, 2) by decide +kernel) live (allowed := allowed)
    (by exact congrArg (fun b => b && true) f2)
    (by rw [sem2]; exact live)
  rw [sem0] at stage0
  rw [sem1] at stage1
  rw [sem2] at stage2
  obtain ⟨out, tail, run, result⟩ := continues next rfl live rfl
    (Regs.get_set_same state.regs .rcx _)
    (fun r h => Regs.get_set_ne state.regs .rcx r _ (Ne.symm h)) rfl
  refine ⟨out, [observation readRoot 4 state, observation addHeader 4 first, observation checkCarry 2 second],
    tail, rfl, runUntilReturn_prepend stage0 (.inl (by decide))
      (runUntilReturn_prepend stage1 (.inl (by decide))
        (runUntilReturn_prepend stage2 (.inl (by decide)) run)), result, ?_⟩
  simp [encodeSizeAddTrace, stackEvent, traceMark, observation, readRoot, addHeader, checkCarry,
    first, second, Regs.get_set_ne, pc, address] <;> rfl


private def writeSize : Form := .move .q (.mem { base := some .rbp }) (.reg .rcx)
@[simp] private theorem result_store_accesses (state : Cpu) :
    writeSize.accesses 4 state = [⟨.write, state.regs.get .rbp, 8⟩] := by
  change [Access.mk .write (({base := some .rbp} : Ea).addr state (state.rip + 4)) 8] = _
  simp [Ea.addr, Ea.offset, Cpu.getReg, Size.bytes] <;> rfl

private def toReturn : Form := .jump 5
private def overflowStatus : Form := .move .d (.reg .rax) (.imm 7)

set_option maxRecDepth 12000 in
/-- A fitting size is stored in the caller's u64 output word. The native
branch then skips the overflow status instruction. -/
theorem encode_size_store_result {code : Crypto.Baseline.Region} {state : Cpu}
    {allowed : Access → Bool} {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x380) (loaded : ImageLoaded code.base state.mem) (live : state.ms = none)
    (valid : code.Valid) (imageFits : image.size ≤ code.bytes)
    (safe : canonical (code.base + 0x38b) = true)
    (f0 : allowed ⟨.fetch, code.base + 0x380, 4⟩ = true)
    (f1 : allowed ⟨.fetch, code.base + 0x384, 2⟩ = true)
    (write : allowed ⟨.write, state.regs.get .rbp, 8⟩ = true)
    (outside : ∀ lane < 8, ¬ code.Contains (state.regs.get .rbp + BitVec.ofNat 64 lane))
    (continues : ∀ next : Cpu, next.rip = code.base + 0x38b → next.ms = none →
      next.mem = state.mem.writeSize .q (state.regs.get .rbp) (state.regs.get .rcx) →
      next.regs = state.regs → next.flags = state.flags →
      ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 2) next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length = 2 ∧
      runUntilReturn code.base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail ∧
      head = encodeSizeStoreTrace code.base (state.regs.get .rsp) (state.regs.get .rbp) := by
  let stored : Cpu := { state with
    mem := state.mem.writeSize .q (state.regs.get .rbp) (state.regs.get .rcx)
    rip := code.base + 0x384 }
  let next : Cpu := { stored with rip := code.base + 0x38b }
  have addr (rip : Val) : Ea.addr { base := some .rbp } state rip = state.regs.get .rbp := by
    simp [Ea.addr, Ea.offset]
  have sem0 : X86.step ⟨writeSize.operation, 4⟩ state = stored := by
    change X86.step ⟨.mov .q (.mem { base := some .rbp }) (.reg .rcx), 4⟩ state = _
    rw [step_mov_mem_reg .q _ .rcx live rfl, addr, pc]
    simp [stored, BitVec.add_assoc, Cpu.getReg]
  have destination : stored.rip + BitVec.ofNat 64 2 + 5 = code.base + 0x38b := by
    simp [stored, BitVec.add_assoc]
  have sem1 : X86.step ⟨toReturn.operation, 2⟩ stored = next := by
    change X86.step ⟨.jmp (.rel 5), 2⟩ stored = _
    rw [step_jmp_rel 5 (by exact live) (by rwa [destination]), destination]
  have codeStill : ImageLoaded code.base stored.mem := imagePreserved_word_store valid imageFits loaded outside
  have first := stepLoaded_of_image loaded pc
    (show imageDecode 0x380 = some (writeSize, 4) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 4⟩ &&
        (allowed ⟨.write, Ea.addr { base := some .rbp } state _, 8⟩ && true)) = true
      rw [pc, f0, addr, write]
      rfl)
    (by rw [sem0]; exact live)
  have second := stepLoaded_of_image (state := stored) codeStill rfl
    (show imageDecode 0x384 = some (toReturn, 2) by decide +kernel) live (allowed := allowed)
    (by exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  rw [sem0] at first
  rw [sem1] at second
  obtain ⟨out, tail, run, result⟩ := continues next rfl live rfl rfl rfl codeStill
  refine ⟨out, [observation writeSize 4 state, observation toReturn 2 stored], tail, rfl,
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run), result, ?_⟩
  simp [encodeSizeStoreTrace, stackEvent, traceMark, observation, result_store_accesses, toReturn,
    stored, pc, Ea.addr] <;> rfl


/-- The wrapper's own length overflow writes status seven and leaves the
output word untouched. -/
theorem encode_size_set_overflow {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + 0x386) (loaded : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, base + 0x386, 5⟩ = true) :
    stepLoaded base allowed state = some (overflowStatus, encodeSizeOverflowEvent base (state.regs.get .rsp),
      { state with regs := state.regs.set .rax 7, rip := base + 0x38b }) := by
  have sem : X86.step ⟨overflowStatus.operation, 5⟩ state =
      { state with regs := state.regs.set .rax 7, rip := base + 0x38b } := by
    change X86.step ⟨.mov .d (.reg .rax) (.imm 7), 5⟩ state = _
    rw [step_mov_reg_imm .d .rax 7 live]
    simp [pc, Value.writeView, BitVec.add_assoc] <;> rfl
  have step := stepLoaded_of_image loaded pc
    (show imageDecode 0x386 = some (overflowStatus, 5) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 5⟩ && true) = true
      simpa only [pc, Bool.and_true] using fetch)
    (by rw [sem]; exact live)
  rw [sem] at step
  have observed : observation overflowStatus 5 state = encodeSizeOverflowEvent base (state.regs.get .rsp) := by
    simp [observation, overflowStatus, encodeSizeOverflowEvent, stackEvent, traceMark, pc] <;> rfl
  rwa [observed] at step

end Rlp.X86_64
