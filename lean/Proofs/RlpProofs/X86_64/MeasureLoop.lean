import RlpProofs.X86_64.MeasureReturn
import RlpProofs.X86_64.TraceMemory
import RlpProofs.X86_64.MeasureTraceShape

namespace Rlp.X86_64

open X86

private def countTest : Form := .binary .test .q (.reg .r9) (.reg .r9)
private def exitBranch : Form := .branch .e 0x9e

set_option maxRecDepth 10000 in
/-- The actual two-instruction reverse-loop guard branches to the successful
return exactly when the remaining item count is zero. -/
theorem measure_loop_guard {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x2a7) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (canonicalExit : canonical (base + 0x34e) = true)
    (testGrant : allowed ⟨.fetch, base + 0x2a7, 3⟩ = true)
    (branchGrant : allowed ⟨.fetch, base + 0x2aa, 6⟩ = true)
    (continues : ∀ next : Cpu,
      next.rip = (if state.regs.get .r9 = 0 then base + 0x34e else base + 0x2b0) →
      next.mem = state.mem → next.ms = none → next.regs = state.regs →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧ traceReads leading = [] ∧ traceShape leading = measureGuardShape base ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let tested := X86.step ⟨countTest.operation, 3⟩ state
  have testSem : tested = { state with
      flags := Flags.logic .q (state.regs.get .r9) (state.oracle.bits state.oracle.cursor) state.flags
      oracle := { state.oracle with cursor := state.oracle.cursor + 1 }
      rip := base + 0x2aa } := by
    change X86.step ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩ state = _
    rw [step_test_reg_reg .q .r9 .r9 live]
    simp [Cpu.getReg, pc, BitVec.add_assoc]
  have testedPC : tested.rip = base + 0x2aa := by rw [testSem]
  have testedLive : tested.ms = none := by rw [testSem]; exact live
  have testedImage : ImageLoaded base tested.mem := by rw [testSem]; exact image
  have first := stepLoaded_of_image image pc
    (show imageDecode 0x2a7 = some (countTest, 3) by decide +kernel) live
    (allowed := allowed) (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using testGrant) testedLive
  have zero : Cc.e.eval tested.flags = decide (state.regs.get .r9 = 0) := by
    rw [testSem]
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]
    exact Bool.beq_eq_decide_eq _ _
  have targetAddr : tested.rip + BitVec.ofNat 64 6 + 0x9e = base + 0x34e := by
    rw [testedPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have safe : Cc.e.eval tested.flags = true → canonical (tested.rip + BitVec.ofNat 64 6 + 0x9e) = true := by
    intro _
    rwa [targetAddr]
  let nextPC := if state.regs.get .r9 = 0 then base + 0x34e else base + 0x2b0
  have sem : X86.step ⟨exitBranch.operation, 6⟩ tested = { tested with rip := nextPC } := by
    change X86.step ⟨.jcc .e 0x9e, 6⟩ tested = _
    rw [step_jcc .e 0x9e testedLive safe, zero, targetAddr, testedPC]
    simp [nextPC, BitVec.add_assoc]
  have second := stepLoaded_of_image testedImage testedPC
    (show imageDecode 0x2aa = some (exitBranch, 6) by decide +kernel) testedLive
    (allowed := allowed) (by
      change (allowed ⟨.fetch, tested.rip, 6⟩ && true) = true
      simpa only [testedPC, Bool.and_true] using branchGrant)
    (by rw [sem]; exact testedLive)
  rw [sem] at second
  have testMem : tested.mem = state.mem := by rw [testSem]
  have testRegs : tested.regs = state.regs := by rw [testSem]
  obtain ⟨out, tail, run, result⟩ := continues {tested with rip := nextPC} rfl testMem testedLive testRegs
  refine ⟨out, [observation countTest 3 state, observation exitBranch 6 tested], tail, rfl, rfl, ?_, ?_, result⟩
  · simp [traceShape, Event.normalized, measureGuardShape, traceMark, observation, pc, testedPC, countTest, exitBranch] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run)

private def scratchAdvance : Form := .binary .add .q (.reg .rdx) (.imm 8)

set_option maxRecDepth 10000 in
/-- With adequate capacity, the actual entry branch falls through and advances
RDX past the public scratch header before the reverse loop. -/
theorem measure_start_loop {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x29d) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (enough : state.flags.cf = false)
    (branchGrant : allowed ⟨.fetch, base + 0x29d, 6⟩ = true)
    (addGrant : allowed ⟨.fetch, base + 0x2a3, 4⟩ = true)
    (continues : ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2)
      { state with
        regs := state.regs.set .rdx (state.regs.get .rdx + 8)
        flags := Flags.add .q (state.regs.get .rdx) 8 state.flags
        rip := base + 0x2a7 } = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧ traceReads leading = [] ∧
      traceShape leading = [traceMark base 0x29d 6, traceMark base 0x2a3 4] ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, leading ++ tail) ∧
      post out tail := by
  let jump : Form := .branch .b 0xae
  let afterBranch : Cpu := { state with rip := base + 0x2a3 }
  have untaken : Cc.b.eval state.flags = false := enough
  have safe : Cc.b.eval state.flags = true →
      canonical (state.rip + BitVec.ofNat 64 6 + 0xae) = true := by
    rw [untaken]
    intro impossible
    contradiction
  have branchSem : X86.step ⟨jump.operation, 6⟩ state = afterBranch := by
    change X86.step ⟨.jcc .b 0xae, 6⟩ state = _
    rw [step_jcc .b 0xae live safe]
    simp [afterBranch, untaken, pc, BitVec.add_assoc]
  have first := stepLoaded_of_image image pc (show imageDecode 0x29d = some (jump, 6) by decide +kernel)
    (allowed := allowed) live
    (by
      change (allowed ⟨.fetch, state.rip, 6⟩ && true) = true
      simpa only [pc, Bool.and_true] using branchGrant)
    (by rw [branchSem]; exact live)
  rw [branchSem] at first
  have addSem : X86.step ⟨scratchAdvance.operation, 4⟩ afterBranch = {
      state with
        regs := state.regs.set .rdx (state.regs.get .rdx + 8)
        flags := Flags.add .q (state.regs.get .rdx) 8 state.flags
        rip := base + 0x2a7 } := by
    simp [scratchAdvance, afterBranch, Form.operation, X86.step, Cpu.stopped,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.getReg, live,
      Flags.addResult, BitVec.add_assoc, wellFormed2, Operand.isMem]
  have second := stepLoaded_of_image (state := afterBranch) image rfl
    (show imageDecode 0x2a3 = some (scratchAdvance, 4) by decide +kernel)
    (allowed := allowed) live
    (by change (allowed ⟨.fetch, base + 0x2a3, 4⟩ && true) = true
        exact congrArg (fun x => x && true) addGrant)
    (by rw [addSem]; exact live)
  rw [addSem] at second
  obtain ⟨out, tail, run, result⟩ := continues
  refine ⟨out, [observation jump 6 state, observation scratchAdvance 4 afterBranch], tail, rfl, rfl, ?_, ?_, result⟩
  · simp [traceShape, Event.normalized, traceMark, observation, pc, afterBranch, jump, scratchAdvance] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run)

private def nextIndex : Form := .count false .q (.reg .r9)
private def copyIndex : Form := .move .q (.reg .r10) (.reg .r9)
private def recordStride : Form := .shift .shl .q (.reg .r10) (.imm8 5)
private def recordBase : Form := .binary .add .q (.reg .r10) (.reg .r8)

set_option maxRecDepth 10000 in
/-- The nonzero arm of the measure loop decrements the index and computes the
address of its 32-byte preorder record. The pointer is the native register
result, and all four instructions are fetched from the linked image. -/
theorem measure_index_record {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x2b0) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (f0 : allowed ⟨.fetch, base + 0x2b0, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x2b3, 3⟩ = true)
    (f2 : allowed ⟨.fetch, base + 0x2b6, 4⟩ = true)
    (f3 : allowed ⟨.fetch, base + 0x2ba, 3⟩ = true)
    (continues : ∀ next : Cpu, next.rip = base + 0x2bd → next.mem = state.mem → next.ms = none →
      next.regs.get .r9 = state.regs.get .r9 - 1 →
      next.regs.get .r10 = (state.regs.get .r9 - 1) * 32 + state.regs.get .r8 →
      (∀ r, r ≠ .r9 → r ≠ .r10 → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 4) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 4 ∧ traceReads leading = [] ∧ traceShape leading = measureIndexShape base ∧
      runUntilReturn base allowed sequential (fuel + 4) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let index := state.regs.get .r9 - 1
  let scaled := index <<< 5
  let one : Cpu := { state with
    regs := state.regs.set .r9 index
    flags := Flags.dec .q (state.regs.get .r9) state.flags
    rip := base + 0x2b3 }
  let two : Cpu := { one with
    regs := one.regs.set .r10 index
    rip := base + 0x2b6 }
  let three : Cpu := { two with
    regs := two.regs.set .r10 scaled
    flags := Flags.shiftFlags .shl .q index scaled 5 (two.oracle.bits two.oracle.cursor)
      (two.oracle.bits (two.oracle.cursor + 1)) (two.oracle.bits (two.oracle.cursor + 2)) two.flags
    oracle := { two.oracle with cursor := two.oracle.cursor + 3 }
    rip := base + 0x2ba }
  let four : Cpu := { three with
    regs := three.regs.set .r10 (scaled + state.regs.get .r8)
    flags := Flags.add .q scaled (state.regs.get .r8) three.flags
    rip := base + 0x2bd }
  have sem0 : X86.step ⟨nextIndex.operation, 3⟩ state = one := by
    change X86.step ⟨.un .dec .q (.reg .r9), 3⟩ state = _
    rw [step_dec_reg .q .r9 live]
    simp [one, index, Flags.subResult, Cpu.getReg, pc, BitVec.add_assoc]
  have sem1 : X86.step ⟨copyIndex.operation, 3⟩ one = two := by
    change X86.step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ one = _
    rw [step_mov_reg_reg .q .r10 .r9 (by exact live)]
    simp [two, one, Cpu.getReg, BitVec.add_assoc]
  have sem2 : X86.step ⟨recordStride.operation, 4⟩ two = three := by
    change X86.step ⟨.shift .shl .q (.reg .r10) (.imm8 5), 4⟩ two = _
    rw [step_shift_reg_nonzero .shl .q .r10 5 (by exact live) (by decide)]
    simp [three, two, scaled, Cpu.getReg, Flags.shiftCount, BitVec.add_assoc]
  have sem3 : X86.step ⟨recordBase.operation, 3⟩ three = four := by
    change X86.step ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩ three = _
    rw [step_add_reg_reg .q .r10 .r8 (by exact live)]
    simp [four, three, two, one, Cpu.getReg, Flags.addResult, Regs.get_set_ne, BitVec.add_assoc]
  have first := stepLoaded_of_image image pc
    (show imageDecode 0x2b0 = some (nextIndex, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using f0)
    (by rw [sem0]; exact live)
  have second := stepLoaded_of_image (state := one) image rfl
    (show imageDecode 0x2b3 = some (copyIndex, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x2b3, 3⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  have third := stepLoaded_of_image (state := two) image rfl
    (show imageDecode 0x2b6 = some (recordStride, 4) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x2b6, 4⟩ && true) = true
      exact congrArg (fun b => b && true) f2)
    (by rw [sem2]; exact live)
  have fourth := stepLoaded_of_image (state := three) image rfl
    (show imageDecode 0x2ba = some (recordBase, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x2ba, 3⟩ && true) = true
      exact congrArg (fun b => b && true) f3)
    (by rw [sem3]; exact live)
  rw [sem0] at first
  rw [sem1] at second
  rw [sem2] at third
  rw [sem3] at fourth
  have newIndex : four.regs.get .r9 = index := by
    simp [four, three, two, one, Regs.get_set_ne]
  have record : four.regs.get .r10 = index * 32 + state.regs.get .r8 := by
    change (three.regs.set .r10 (scaled + state.regs.get .r8)).get .r10 = _
    rw [Regs.get_set_same]
    change (index <<< 5) + state.regs.get .r8 = _
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  have keeps (r : GPR) (noIndex : r ≠ .r9) (noPointer : r ≠ .r10) :
      four.regs.get r = state.regs.get r := by
    simp [four, three, two, one, Regs.get_set_ne, Ne.symm noIndex, Ne.symm noPointer]
  obtain ⟨out, tail, following, result⟩ := continues four rfl rfl live newIndex record keeps
  refine ⟨out, [observation nextIndex 3 state, observation copyIndex 3 one,
    observation recordStride 4 two, observation recordBase 3 three], tail, rfl, rfl, ?_, ?_, result⟩
  · simp [traceShape, Event.normalized, measureIndexShape, traceMark, observation, pc, one, two, three, nextIndex, copyIndex, recordStride, recordBase] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide))
        (runUntilReturn_prepend third (.inl (by decide))
          (runUntilReturn_prepend fourth (.inl (by decide)) following)))

end Rlp.X86_64
