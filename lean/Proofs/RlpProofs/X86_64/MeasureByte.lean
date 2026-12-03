import RlpProofs.X86_64.MeasureLoop
import RlpProofs.X86_64.MeasureTraceShape

namespace Rlp.X86_64

open X86

private def byteAddress : Ea := { base := some .rsi, index := some .rax }
private def compareSingleByte : Form := .binary .cmp .b (.mem byteAddress) (.imm (BitVec.ofInt 64 (-128)))
private def longByteBranch : Form := .branch .ae 7

def measureSingleByteAddress (state : Cpu) : Val := state.regs.get .rsi + state.regs.get .rax

set_option maxRecDepth 10000 in
/-- For a one-byte leaf, the actual load and branch distinguish the public
single-byte classes below and above the RLP tag boundary. -/
theorem measure_single_byte_class {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x2d1) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (branchTarget : canonical (base + 0x2de) = true)
    (cmpGrant : allowed ⟨.fetch, base + 0x2d1, 4⟩ = true)
    (branchGrant : allowed ⟨.fetch, base + 0x2d5, 2⟩ = true)
    (read : allowed ⟨.read, measureSingleByteAddress state, 1⟩ = true)
    (continues : ∀ next : Cpu, next.rip =
      (if (state.mem.read (measureSingleByteAddress state)).toNat < 128 then base + 0x2d7 else base + 0x2de) →
      next.mem = state.mem → next.ms = none → next.regs = state.regs →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧ traceReads leading = (Access.mk .read (measureSingleByteAddress state) 1).addresses ∧
      traceShape leading = [traceMark base 0x2d1 4 [⟨.read, measureSingleByteAddress state, 1⟩],
        traceMark base 0x2d5 2] ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let compared := X86.step ⟨compareSingleByte.operation, 4⟩ state
  have address (next : Val) : byteAddress.addr state next = measureSingleByteAddress state := by
    simp [byteAddress, measureSingleByteAddress, Ea.addr, Ea.offset, Scale.toVal]
  have cmpSem : compared = { state with
      flags := Flags.sub .b (state.mem.readSize .b (measureSingleByteAddress state)) 128 state.flags
      rip := base + 0x2d5 } := by
    simp [compared, compareSingleByte, Form.operation, X86.step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, wellFormed2, Operand.isMem,
      byteAddress, Ea.addr, Ea.offset, Scale.toVal, measureSingleByteAddress,
      pc, BitVec.add_assoc] <;> rfl
  have cmpPC : compared.rip = base + 0x2d5 := by rw [cmpSem]
  have cmpImage : ImageLoaded base compared.mem := by rw [cmpSem]; exact image
  have cmpLive : compared.ms = none := by rw [cmpSem]; exact live
  have granted : (observation compareSingleByte 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ &&
      (allowed ⟨.read, byteAddress.addr state (state.rip + 4), 1⟩ && true)) = true
    rw [pc, address, cmpGrant, read]
    rfl
  have first := stepLoaded_of_image image pc
    (show imageDecode 0x2d1 = some (compareSingleByte, 4) by decide +kernel)
    live granted cmpLive
  have safe : Cc.ae.eval compared.flags = true →
      canonical (compared.rip + BitVec.ofNat 64 2 + 7) = true := by
    intro _
    simpa [cmpPC, BitVec.add_assoc] using branchTarget
  have carry : compared.flags.cf = decide ((state.mem.read (measureSingleByteAddress state)).toNat < 128) := by
    rw [cmpSem]
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Mem.readSize, Mem.readN, Size.bytes, Size.mask]
    have byteBound := (state.mem.read (measureSingleByteAddress state)).isLt
    have wide : (state.mem.read (measureSingleByteAddress state)).toNat < 2 ^ 64 := by omega
    change ((state.mem.read (measureSingleByteAddress state)).toNat % (2 ^ 64) &&& (2 ^ 8 - 1) < 128 ↔
      (state.mem.read (measureSingleByteAddress state)).toNat < 128)
    rw [Nat.mod_eq_of_lt wide, Nat.and_two_pow_sub_one_of_lt_two_pow byteBound]
  let nextPC := if (state.mem.read (measureSingleByteAddress state)).toNat < 128 then
    base + 0x2d7 else base + 0x2de
  have sem : X86.step ⟨longByteBranch.operation, 2⟩ compared = {compared with rip := nextPC} := by
    change X86.step ⟨.jcc .ae 7, 2⟩ compared = _
    rw [step_jcc .ae 7 cmpLive safe]
    by_cases small : (state.mem.read (measureSingleByteAddress state)).toNat < 128 <;>
      simp [Cc.eval, carry, small, nextPC, cmpPC, BitVec.add_assoc]
  have second := stepLoaded_of_image cmpImage cmpPC
    (show imageDecode 0x2d5 = some (longByteBranch, 2) by decide +kernel)
    (allowed := allowed) cmpLive (by
      change (allowed ⟨.fetch, compared.rip, 2⟩ && true) = true
      simpa only [cmpPC, Bool.and_true] using branchGrant)
    (by rw [sem]; exact cmpLive)
  rw [sem] at second
  have sameMem : compared.mem = state.mem := by rw [cmpSem]
  have keeps : compared.regs = state.regs := by rw [cmpSem]
  obtain ⟨out, tail, run, result⟩ := continues { compared with rip := nextPC } rfl sameMem cmpLive keeps
  refine ⟨out, [observation compareSingleByte 4 state, observation longByteBranch 2 compared],
    tail, rfl, ?_, ?_, ?_, result⟩
  · change (Access.mk .read (byteAddress.addr state _) 1).addresses = _
    rw [address]
  · simp [traceShape, Event.normalized, traceMark, observation, compareSingleByte, longByteBranch,
      pc, cmpPC, address, Size.bytes] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run)

private def lengthAddress : Ea := { base := some .r10, disp := 16 }
private def loadLength : Form := .move .q (.reg .r11) (.mem lengthAddress)
private def compareOne : Form := .binary .cmp .q (.reg .r11) (.imm 1)
private def nonSingleton : Form := .branch .ne 17

set_option maxRecDepth 10000 in
/-- The loaded byte-string arm reads and tests the record's actual length.
Only the singleton case takes the data-byte classification path. -/
theorem measure_leaf_length {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop} {length : Nat}
    (pc : state.rip = base + 0x2c3) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (longPC : canonical (base + 0x2de) = true)
    (f0 : allowed ⟨.fetch, base + 0x2c3, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x2c7, 4⟩ = true)
    (f2 : allowed ⟨.fetch, base + 0x2cb, 2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .r10 + 16, 8⟩ = true)
    (word : Rlp.Layout.WordAt state.mem.read (state.regs.get .r10) 16 length)
    (continues : ∀ next : Cpu,
      next.rip = (if length = 1 then base + 0x2cd else base + 0x2de) →
      next.mem = state.mem → next.ms = none → next.regs = state.regs.set .r11 (BitVec.ofNat 64 length) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 3) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 3 ∧
      traceReads leading = (Access.mk .read (state.regs.get .r10 + 16) 8).addresses ∧
      traceShape leading = leafLengthShape base (state.regs.get .r10) ∧
      runUntilReturn base allowed sequential (fuel + 3) 0 tick state = some (out, leading ++ tail) ∧
      post out tail := by
  let size := BitVec.ofNat 64 length
  let loaded : Cpu := { state with
    regs := state.regs.set .r11 size
    rip := base + 0x2c7 }
  let compared : Cpu := { loaded with
    flags := Flags.sub .q size 1 state.flags
    rip := base + 0x2cb }
  have address (next : Val) : lengthAddress.addr state next = state.regs.get .r10 + 16 := by
    simp [lengthAddress, Ea.addr, Ea.offset]
  have readSize : state.mem.readSize .q (state.regs.get .r10 + 16) = size := read_word_at word
  have sem0 : X86.step ⟨loadLength.operation, 4⟩ state = loaded := by
    change X86.step ⟨.mov .q (.reg .r11) (.mem lengthAddress), 4⟩ state = _
    rw [step_mov_reg_mem .q .r11 lengthAddress live rfl, address, readSize, pc]
    simp [loaded, BitVec.add_assoc]
  have sem1 : X86.step ⟨compareOne.operation, 4⟩ loaded = compared := by
    change X86.step ⟨.bin .cmp .q (.reg .r11) (.imm 1), 4⟩ loaded = _
    rw [step_cmp_reg_imm .q .r11 1 (by exact live)]
    simp [compared, loaded, Cpu.getReg, BitVec.add_assoc]
  have thenLong : Cc.ne.eval compared.flags = decide (length ≠ 1) := by
    have fits : length < 2 ^ 64 := word.1
    have one : (size - 1 = 0) ↔ length = 1 := by
      constructor
      · intro zero
        have eq : size = 1 := by
          have cancel := BitVec.sub_add_cancel size 1
          rw [zero] at cancel
          exact cancel.symm
        have natural := congrArg BitVec.toNat eq
        change (BitVec.ofNat 64 length).toNat = _ at natural
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at natural
        exact natural
      · intro equal
        simp [size, equal]
    simp only [compared, Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult,
      Value.isZero, Value.trunc_q]
    change (!((size - 1#64) == 0#64)) = decide (length ≠ 1)
    rw [Bool.beq_eq_decide_eq]
    have compareOne : size - 1#64 = 0#64 ↔ length = 1 := one
    simp only [compareOne, decide_not]

  have safe : Cc.ne.eval compared.flags = true →
      canonical (compared.rip + BitVec.ofNat 64 2 + 17) = true := by
    intro _
    simpa [compared, BitVec.add_assoc] using longPC
  let nextPC := if length = 1 then base + 0x2cd else base + 0x2de
  have sem2 : X86.step ⟨nonSingleton.operation, 2⟩ compared = {compared with rip := nextPC} := by
    change X86.step ⟨.jcc .ne 17, 2⟩ compared = _
    rw [step_jcc .ne 17 (by exact live) safe, thenLong]
    by_cases singleton : length = 1 <;> simp [singleton, nextPC, compared, BitVec.add_assoc]
  have canLoad : (observation loadLength 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ &&
      (allowed ⟨.read, lengthAddress.addr state (state.rip + 4), 8⟩ && true)) = true
    rw [pc, address, f0, read]
    rfl
  have step0 := stepLoaded_of_image image pc
    (show imageDecode 0x2c3 = some (loadLength, 4) by decide +kernel)
    live canLoad (by rw [sem0]; exact live)
  have step1 := stepLoaded_of_image (state := loaded) image rfl
    (show imageDecode 0x2c7 = some (compareOne, 4) by decide +kernel) live
    (allowed := allowed) (by
      change (allowed ⟨.fetch, base + 0x2c7, 4⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  have step2 := stepLoaded_of_image (state := compared) image rfl
    (show imageDecode 0x2cb = some (nonSingleton, 2) by decide +kernel) live
    (allowed := allowed) (by
      change (allowed ⟨.fetch, base + 0x2cb, 2⟩ && true) = true
      exact congrArg (fun b => b && true) f2)
    (by rw [sem2]; exact live)
  rw [sem0] at step0
  rw [sem1] at step1
  rw [sem2] at step2
  obtain ⟨out, tail, later, result⟩ := continues { compared with rip := nextPC } rfl rfl live rfl
  refine ⟨out, [observation loadLength 4 state, observation compareOne 4 loaded,
    observation nonSingleton 2 compared], tail, rfl, ?_, ?_, ?_, result⟩
  · change (Access.mk .read (lengthAddress.addr state _) 8).addresses = _
    simp [lengthAddress, Ea.addr, Ea.offset]
  · simp [traceShape, Event.normalized, leafLengthShape, traceMark, observation, loadLength,
      compareOne, nonSingleton, pc, loaded, compared, lengthAddress, Ea.addr, Ea.offset, Size.bytes] <;> rfl
  · exact runUntilReturn_prepend step0 (.inl (by decide))
      (runUntilReturn_prepend step1 (.inl (by decide))
        (runUntilReturn_prepend step2 (.inl (by decide)) later))

private def leafOffsetAddress : Ea := { base := some .r10, disp := 8 }
def leafOffsetForm : Form := .move .q (.reg .rax) (.mem leafOffsetAddress)

set_option maxRecDepth 10000 in
/-- The singleton probe uses the offset from the current native record. -/
theorem measure_leaf_offset {base : Val} {state : Cpu} {allowed : Access → Bool} {offset : Nat}
    (pc : state.rip = base + 0x2cd) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (fetch : allowed ⟨.fetch, base + 0x2cd, 4⟩ = true)
    (read : allowed ⟨.read, state.regs.get .r10 + 8, 8⟩ = true)
    (word : Rlp.Layout.WordAt state.mem.read (state.regs.get .r10) 8 offset) :
    stepLoaded base allowed state = some
      (leafOffsetForm, observation leafOffsetForm 4 state,
        { state with regs := state.regs.set .rax (BitVec.ofNat 64 offset), rip := base + 0x2d1 }) := by
  have addr (next : Val) : leafOffsetAddress.addr state next = state.regs.get .r10 + 8 := by
    simp [leafOffsetAddress, Ea.addr, Ea.offset]
  have contents : state.mem.readSize .q (state.regs.get .r10 + 8) = BitVec.ofNat 64 offset :=
    read_word_at word
  have sem : X86.step ⟨leafOffsetForm.operation, 4⟩ state =
      { state with regs := state.regs.set .rax (BitVec.ofNat 64 offset), rip := base + 0x2d1 } := by
    change X86.step ⟨.mov .q (.reg .rax) (.mem leafOffsetAddress), 4⟩ state = _
    rw [step_mov_reg_mem .q .rax leafOffsetAddress live rfl, addr, contents, pc]
    simp [BitVec.add_assoc]
  have grant : (observation leafOffsetForm 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ &&
      (allowed ⟨.read, leafOffsetAddress.addr state (state.rip + 4), 8⟩ && true)) = true
    rw [addr, pc, fetch, read]
    rfl
  have actual := stepLoaded_of_image image pc
    (show imageDecode 0x2cd = some (leafOffsetForm, 4) by decide +kernel) live grant
    (by rw [sem]; exact live)
  rw [sem] at actual
  exact actual

theorem leafOffset_reads (state : Cpu) :
    traceReads [observation leafOffsetForm 4 state] = (Access.mk .read (state.regs.get .r10 + 8) 8).addresses := by
  change (Access.mk .read (leafOffsetAddress.addr state _) 8).addresses = _
  simp [leafOffsetAddress, Ea.addr, Ea.offset]

theorem leafOffset_shape {state : Cpu} {base : Val} (pc : state.rip = base + 0x2cd) :
    traceShape [observation leafOffsetForm 4 state] =
      [traceMark base 0x2cd 4 [⟨.read, state.regs.get .r10 + 8, 8⟩]] := by
  simp [traceShape, Event.normalized, traceMark, observation, leafOffsetForm, leafOffsetAddress,
    Ea.addr, Ea.offset, Size.bytes, pc] <;> rfl

private def singletonSize : Form := .move .d (.reg .rdi) (.imm 1)
private def singletonStoreJump : Form := .jump 0x67

set_option maxRecDepth 10000 in
/-- The below-0x80 singleton branch produces encoded length one and jumps to
the scratch store. -/
theorem measure_leaf_singleton {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x2d7) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (target : canonical (base + 0x345) = true)
    (f0 : allowed ⟨.fetch, base + 0x2d7, 5⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x2dc, 2⟩ = true)
    (continues : ∀ next : Cpu, next.rip = base + 0x345 → next.mem = state.mem → next.ms = none →
      next.regs = state.regs.set .rdi 1 →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧ traceReads leading = [] ∧
      traceShape leading = [traceMark base 0x2d7 5, traceMark base 0x2dc 2] ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, leading ++ tail) ∧
      post out tail := by
  let lengthSet : Cpu := { state with regs := state.regs.set .rdi 1, rip := base + 0x2dc }
  let toStore : Cpu := { lengthSet with rip := base + 0x345 }
  have sem0 : X86.step ⟨singletonSize.operation, 5⟩ state = lengthSet := by
    change X86.step ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ state = _
    rw [step_mov_reg_imm .d .rdi 1 live, pc]
    simp [lengthSet, Value.writeView, BitVec.add_assoc] <;> rfl
  have safe : canonical (lengthSet.rip + BitVec.ofNat 64 2 + 0x67) = true := by
    simpa [lengthSet, BitVec.add_assoc] using target
  have sem1 : X86.step ⟨singletonStoreJump.operation, 2⟩ lengthSet = toStore := by
    change X86.step ⟨.jmp (.rel 0x67), 2⟩ lengthSet = _
    rw [step_jmp_rel 0x67 (by exact live) safe]
    simp [toStore, lengthSet, BitVec.add_assoc]
  have first := stepLoaded_of_image image pc
    (show imageDecode 0x2d7 = some (singletonSize, 5) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 5⟩ && true) = true
      simpa only [pc, Bool.and_true] using f0)
    (by rw [sem0]; exact live)
  have second := stepLoaded_of_image (state := lengthSet) image rfl
    (show imageDecode 0x2dc = some (singletonStoreJump, 2) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x2dc, 2⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  rw [sem0] at first
  rw [sem1] at second
  obtain ⟨out, tail, run, result⟩ := continues toStore rfl rfl live rfl
  refine ⟨out, [observation singletonSize 5 state, observation singletonStoreJump 2 lengthSet],
    tail, rfl, rfl, ?_, ?_, result⟩
  · simp [traceShape, Event.normalized, traceMark, observation, pc, lengthSet, singletonSize, singletonStoreJump] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run)

end Rlp.X86_64
