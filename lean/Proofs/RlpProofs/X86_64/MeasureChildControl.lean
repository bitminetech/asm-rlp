import RlpProofs.X86_64.MeasureChild
import RlpProofs.X86_64.MeasureTraceShape

namespace Rlp.X86_64

open X86

private def checkChild : Form := .binary .cmp .q (.reg .rcx) (.reg .r11)
private def doneChildren : Form := .branch .ae 0x14

set_option maxRecDepth 10000 in
/-- The loaded child-loop guard finishes at the list header only when the
current preorder position reaches its exclusive subtree end. -/
theorem measure_child_test {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x30e) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (canonicalEnd : canonical (base + 0x327) = true)
    (f0 : allowed ⟨.fetch, base + 0x30e, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x311, 2⟩ = true)
    (continues : ∀ next : Cpu,
      next.rip = (if (state.regs.get .rcx).toNat < (state.regs.get .r11).toNat then
        base + 0x313 else base + 0x327) →
      next.mem = state.mem → next.ms = none → next.regs = state.regs →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧ traceReads leading = [] ∧ traceShape leading = childTestShape base ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, leading ++ tail) ∧ post out tail := by
  let compared : Cpu := { state with
    flags := Flags.sub .q (state.regs.get .rcx) (state.regs.get .r11) state.flags
    rip := base + 0x311 }
  have sem0 : X86.step ⟨checkChild.operation, 3⟩ state = compared := by
    change X86.step ⟨.bin .cmp .q (.reg .rcx) (.reg .r11), 3⟩ state = _
    rw [step_cmp_reg_reg .q .rcx .r11 live]
    simp [compared, Cpu.getReg, pc, BitVec.add_assoc]
  have carry : compared.flags.cf = decide ((state.regs.get .rcx).toNat < (state.regs.get .r11).toNat) := by
    simp [compared, Flags.sub, Flags.subCF, Value.uval]
  have safe : Cc.ae.eval compared.flags = true →
      canonical (compared.rip + BitVec.ofNat 64 2 + 0x14) = true := by
    intro _
    simpa [compared, BitVec.add_assoc] using canonicalEnd
  let nextPC := if (state.regs.get .rcx).toNat < (state.regs.get .r11).toNat then
    base + 0x313 else base + 0x327
  have sem1 : X86.step ⟨doneChildren.operation, 2⟩ compared = {compared with rip := nextPC} := by
    change X86.step ⟨.jcc .ae 0x14, 2⟩ compared = _
    rw [step_jcc .ae 0x14 (by exact live) safe, Cc.eval, carry]
    by_cases more : (state.regs.get .rcx).toNat < (state.regs.get .r11).toNat <;>
      simp [more, nextPC, compared, BitVec.add_assoc]
  have first := stepLoaded_of_image image pc
    (show imageDecode 0x30e = some (checkChild, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using f0)
    (by rw [sem0]; exact live)
  have second := stepLoaded_of_image (state := compared) image rfl
    (show imageDecode 0x311 = some (doneChildren, 2) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x311, 2⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  rw [sem0] at first
  rw [sem1] at second
  obtain ⟨out, tail, run, result⟩ := continues { compared with rip := nextPC } rfl rfl live rfl
  refine ⟨out, [observation checkChild 3 state, observation doneChildren 2 compared], tail, rfl, rfl, ?_, ?_, result⟩
  · simp [traceShape, Event.normalized, childTestShape, traceMark, observation, pc, compared, checkChild, doneChildren] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run)

private def copyChildCursor : Form := .move .q (.reg .rax) (.reg .rcx)
private def scaleChildCursor : Form := .shift .shl .q (.reg .rax) (.imm8 5)
private def childSpanAddress : Ea := { base := some .r8, index := some .rax, disp := 24 }
private def advanceChildCursor : Form := .binary .add .q (.reg .rcx) (.mem childSpanAddress)
private def jumpChildTest : Form := .jump (BitVec.ofInt 64 (-25))

def measureChildRecord (state : Cpu) : Val :=
  state.regs.get .r8 + state.regs.get .rcx * 32

set_option maxRecDepth 10000 in
/-- After a child is accumulated, the actual machine reads its subtree span,
advances past all of that child's descendants and returns to the child guard. -/
theorem measure_child_advance {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop} {span : Nat}
    (pc : state.rip = base + 0x319) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (back : canonical (base + 0x30e) = true)
    (f0 : allowed ⟨.fetch, base + 0x319, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x31c, 4⟩ = true)
    (f2 : allowed ⟨.fetch, base + 0x320, 5⟩ = true)
    (f3 : allowed ⟨.fetch, base + 0x325, 2⟩ = true)
    (read : allowed ⟨.read, measureChildRecord state + 24, 8⟩ = true)
    (word : Rlp.Layout.WordAt state.mem.read (measureChildRecord state) 24 span)
    (continues : ∀ next : Cpu, next.rip = base + 0x30e → next.mem = state.mem → next.ms = none →
      next.regs.get .rcx = state.regs.get .rcx + BitVec.ofNat 64 span →
      (∀ r, r ≠ .rcx → r ≠ .rax → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 4) next = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 4 ∧
      traceReads leading = (Access.mk .read (measureChildRecord state + 24) 8).addresses ∧
      traceShape leading = childAdvanceShape base (measureChildRecord state) ∧
      runUntilReturn base allowed sequential (fuel + 4) 0 tick state = some (out, leading ++ tail) ∧ post out tail := by
  let cursor := state.regs.get .rcx
  let scaled := cursor <<< 5
  let spanWord := BitVec.ofNat 64 span
  let one : Cpu := { state with
    regs := state.regs.set .rax cursor
    rip := base + 0x31c }
  let two : Cpu := { one with
    regs := one.regs.set .rax scaled
    flags := Flags.shiftFlags .shl .q cursor scaled 5 (one.oracle.bits one.oracle.cursor)
      (one.oracle.bits (one.oracle.cursor + 1)) (one.oracle.bits (one.oracle.cursor + 2)) one.flags
    oracle := { one.oracle with cursor := one.oracle.cursor + 3 }
    rip := base + 0x320 }
  let three : Cpu := { two with
    regs := two.regs.set .rcx (cursor + spanWord)
    flags := Flags.add .q cursor spanWord two.flags
    rip := base + 0x325 }
  let four : Cpu := { three with rip := base + 0x30e }
  have sem0 : X86.step ⟨copyChildCursor.operation, 3⟩ state = one := by
    change X86.step ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ state = _
    rw [step_mov_reg_reg .q .rax .rcx live]
    simp [one, cursor, Cpu.getReg, pc, BitVec.add_assoc]
  have sem1 : X86.step ⟨scaleChildCursor.operation, 4⟩ one = two := by
    change X86.step ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩ one = _
    rw [step_shift_reg_nonzero .shl .q .rax 5 (by exact live) (by decide)]
    simp [two, one, scaled, Cpu.getReg, Flags.shiftCount, BitVec.add_assoc]
  have address (next : Val) : childSpanAddress.addr two next = measureChildRecord state + 24 := by
    simp [childSpanAddress, two, one, Ea.addr, Ea.offset, Scale.toVal, measureChildRecord, scaled, cursor]
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  have operand : state.mem.readSize .q (measureChildRecord state + 24) = spanWord := read_word_at word
  have sem2 : X86.step ⟨advanceChildCursor.operation, 5⟩ two = three := by
    simp [advanceChildCursor, Form.operation, X86.step, Cpu.stopped, show two.ms = none from live,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.getReg,
      Flags.addResult, wellFormed2, Operand.isMem, three, address,
      show childSpanAddress.lock = false by rfl]
    change state.mem.readSize .q (measureChildRecord state + 24#64) = _ at operand
    rw [operand]
    simp [two, one, cursor, Regs.get_set_ne, BitVec.add_assoc]
  have jumpTarget : three.rip + BitVec.ofNat 64 2 + BitVec.ofInt 64 (-25) = base + 0x30e := by
    simp [three, BitVec.add_assoc]
  have jumpSafe : canonical (three.rip + BitVec.ofNat 64 2 + BitVec.ofInt 64 (-25)) = true := by
    rwa [jumpTarget]
  have sem3 : X86.step ⟨jumpChildTest.operation, 2⟩ three = four := by
    change X86.step ⟨.jmp (.rel (BitVec.ofInt 64 (-25))), 2⟩ three = _
    rw [step_jmp_rel _ (by exact live) jumpSafe, jumpTarget]
  have step0 := stepLoaded_of_image image pc
    (show imageDecode 0x319 = some (copyChildCursor, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using f0)
    (by rw [sem0]; exact live)
  have step1 := stepLoaded_of_image (state := one) image rfl
    (show imageDecode 0x31c = some (scaleChildCursor, 4) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x31c, 4⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  have step2 := stepLoaded_of_image (state := two) image rfl
    (show imageDecode 0x320 = some (advanceChildCursor, 5) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x320, 5⟩ &&
        (allowed ⟨.read, childSpanAddress.addr two (two.rip + 5), 8⟩ && true)) = true
      rw [address, f2, read]
      rfl)
    (by rw [sem2]; exact live)
  have step3 := stepLoaded_of_image (state := three) image rfl
    (show imageDecode 0x325 = some (jumpChildTest, 2) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x325, 2⟩ && true) = true
      exact congrArg (fun b => b && true) f3)
    (by rw [sem3]; exact live)
  rw [sem0] at step0
  rw [sem1] at step1
  rw [sem2] at step2
  rw [sem3] at step3
  have result : four.regs.get .rcx = cursor + spanWord := by simp [four, three]
  have kept (r : GPR) (notC : r ≠ .rcx) (notA : r ≠ .rax) : four.regs.get r = state.regs.get r := by
    simp [four, three, two, one, Regs.get_set_ne, Ne.symm notC, Ne.symm notA]
  obtain ⟨out, tail, next, promise⟩ := continues four rfl rfl live result kept
  refine ⟨out, [observation copyChildCursor 3 state, observation scaleChildCursor 4 one,
    observation advanceChildCursor 5 two, observation jumpChildTest 2 three], tail, rfl, ?_, ?_, ?_, promise⟩
  · change (Access.mk .read (childSpanAddress.addr two (two.rip + 5)) 8).addresses = _
    rw [address]
  · have firstPC : one.rip = base + 0x31c := rfl
    have scaledPC : two.rip = base + 0x320 := rfl
    have lastPC : three.rip = base + 0x325 := rfl
    simp [traceShape, Event.normalized, childAdvanceShape, traceMark, observation, pc,
      copyChildCursor, scaleChildCursor, advanceChildCursor, jumpChildTest, firstPC, scaledPC, lastPC,
      address, Size.bytes]
  · exact runUntilReturn_prepend step0 (.inl (by decide))
      (runUntilReturn_prepend step1 (.inl (by decide))
        (runUntilReturn_prepend step2 (.inl (by decide))
          (runUntilReturn_prepend step3 (.inl (by decide)) next)))

end Rlp.X86_64
