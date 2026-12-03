import RlpProofs.X86_64.EncodeSites
import RlpProofs.X86_64.EncodeSaveBlock
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

private def alignEncode : Form := .binary .sub .q (.reg .rsp) (.imm 8)
private def enterMeasure : Form := .call (BitVec.ofInt 64 (-0x13f))

def encodeAlloc (base : Val) (state : Cpu) : Cpu :=
  let sp := state.regs.get .rsp
  {state with
    regs := state.regs.set .rsp (sp - 8)
    rip := base + 0x3ae
    flags := Flags.sub .q sp 8 state.flags}

private def encodeArgs (base : Val) (state : Cpu) : Cpu :=
  let i := linkedRegMove base 0x3b1 .r12 .rdi state
  let d := linkedRegMove base 0x3b4 .rbx .rsi i
  let s := linkedRegMove base 0x3b7 .rbp .rdx d
  linkedRegMove base 0x3ba .r13 .rcx s

def encodeNestedState (base callerSP : Val) (state : Cpu) : Cpu :=
  let args := encodeArgs base (encodeAlloc base state)
  let linkSlot := callerSP - 64
  {args with
    regs := args.regs.set .rsp linkSlot
    rip := base + 0x280
    mem := args.mem.writeSize .q linkSlot (base + 0x3bf)}

def encodeMeasureReady (base : Val) (before : Cpu) : Cpu :=
  encodeNestedState base (before.regs.get .rsp) (encodePushSix base before)

theorem encode_ready_rsp (base : Val) (before : Cpu) :
    (encodeMeasureReady base before).regs.get .rsp = before.regs.get .rsp - 64 := by
  simp [encodeMeasureReady, encodeNestedState, Regs.get_set_same]

theorem encode_ready_live (base : Val) (before : Cpu) :
    (encodeMeasureReady base before).ms = before.ms := by
  simp only [encodeMeasureReady, encodeNestedState, encodeArgs, encodeAlloc, linkedRegMove,
    encodePushSix, encodePushFive, encodePushFour, encodePushThree, encodePushTwo, encodePushOne, pushed]

theorem encode_ready_df (base : Val) (before : Cpu) :
    (encodeMeasureReady base before).flags.df = before.flags.df := by
  simp only [encodeMeasureReady, encodeNestedState, encodeArgs, encodeAlloc, linkedRegMove, Flags.sub, Flags.fromResult,
    encodePushSix, encodePushFive, encodePushFour, encodePushThree, encodePushTwo, encodePushOne, pushed]

theorem encode_ready_word (base : Val) (before : Cpu) :
    (encodeMeasureReady base before).mem.readSize .q (before.regs.get .rsp - 64) = base + 0x3bf := by
  change ((encodePushSix base before).mem.writeSize .q (before.regs.get .rsp - 64) _).readSize .q _ = _
  exact readSize_writeSize_q _ _ _

theorem encode_alloc_cursor (base : Val) (before : Cpu) :
    (encodeAlloc base (encodePushSix base before)).regs.get .rsp = before.regs.get .rsp - 56 := by
  unfold encodeAlloc
  rw [Regs.get_set_same, encode_push_six_cursor, BitVec.sub_sub]
  rfl

theorem encode_ready_register {base : Val} {before : Cpu} {r : GPR}
    (other : r ≠ .rsp) (i : r ≠ .r12) (d : r ≠ .rbx) (s : r ≠ .rbp) (o : r ≠ .r13) :
    (encodeMeasureReady base before).regs.get r = before.regs.get r := by
  simp [encodeMeasureReady, encodeNestedState, encodeArgs, linkedRegMove, encodeAlloc, Regs.get_set_ne,
    Ne.symm other, Ne.symm i, Ne.symm d, Ne.symm s, Ne.symm o, encode_push_six_register, other]

theorem encode_ready_copies (base : Val) (before : Cpu) :
    (encodeMeasureReady base before).regs.get .r12 = before.regs.get .rdi ∧
    (encodeMeasureReady base before).regs.get .rbx = before.regs.get .rsi ∧
    (encodeMeasureReady base before).regs.get .rbp = before.regs.get .rdx ∧
    (encodeMeasureReady base before).regs.get .r13 = before.regs.get .rcx := by
  simp [encodeMeasureReady, encodeNestedState, encodeArgs, linkedRegMove, encodeAlloc, Regs.get_set_same, Regs.get_set_ne,
    encode_push_six_register]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem encode_prepare_measure_core
    {call : Call} {place : Placement} {authority : Authority} {before state : Cpu}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (entry : Entry target .encode call place authority before)
    (loaded : ImageLoaded place.code.base state.mem)
    (pc : state.rip = place.code.base + 0x3aa) (live : state.ms = none)
    (cursor : state.regs.get .rsp = before.regs.get .rsp - 48)
    (continues : ImageLoaded place.code.base (encodeNestedState place.code.base (before.regs.get .rsp) state).mem →
      ∃ out tail, runUntilReturn place.code.base (permits authority) sequential fuel 1 (tick + 6)
        (encodeNestedState place.code.base (before.regs.get .rsp) state) = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = encodeSetupTrace place.code.base (before.regs.get .rsp) ∧
      (∀ e ∈ head, EncoderEventSite place.code.base e) ∧ runUntilReturn place.code.base (permits authority) sequential
      (fuel + 6) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let base := place.code.base
  let allocated := encodeAlloc base state
  let i := linkedRegMove base 0x3b1 .r12 .rdi allocated
  let d := linkedRegMove base 0x3b4 .rbx .rsi i
  let s := linkedRegMove base 0x3b7 .rbp .rdx d
  let args := encodeArgs base allocated
  let ready := encodeNestedState base (before.regs.get .rsp) state
  have native := entry.2.2.2.2
  have fetch (off width : Nat) (inside : off + width ≤ image.size) :
      permits authority ⟨.fetch, base + BitVec.ofNat 64 off, width⟩ = true := encode_grants_fetch entry inside
  have alignSem : X86.step ⟨alignEncode.operation, 4⟩ state = allocated := by
    change X86.step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ state = _
    rw [step_sub_reg_imm .q .rsp 8 live]
    simp [allocated, encodeAlloc, pc, Cpu.getReg, Flags.subResult, BitVec.add_assoc] <;> rfl
  have align := stepLoaded_of_image (state := state) loaded pc
    (show imageDecode 0x3aa = some (alignEncode, 4) by decide +kernel) live (allowed := permits authority)
    (by
      change (permits authority ⟨.fetch, state.rip, 4⟩ && true) = true
      rw [pc]
      exact congrArg (fun b => b && true) (fetch _ _ (by decide +kernel)))
    (by rw [alignSem]; exact live)
  rw [alignSem] at align
  have first := linked_move_reg (state := allocated)
    (show imageDecode 0x3ae = some (.move .q (.reg .r12) (.reg .rdi), 3) by decide +kernel)
    rfl loaded live (fetch _ _ (by decide +kernel))
  have second := linked_move_reg (state := i)
    (show imageDecode 0x3b1 = some (.move .q (.reg .rbx) (.reg .rsi), 3) by decide +kernel)
    rfl loaded live (fetch _ _ (by decide +kernel))
  have third := linked_move_reg (state := d)
    (show imageDecode 0x3b4 = some (.move .q (.reg .rbp) (.reg .rdx), 3) by decide +kernel)
    rfl loaded live (fetch _ _ (by decide +kernel))
  have fourth := linked_move_reg (state := s)
    (show imageDecode 0x3b7 = some (.move .q (.reg .r13) (.reg .rcx), 3) by decide +kernel)
    rfl loaded live (fetch _ _ (by decide +kernel))
  have stack : args.regs.get .rsp - 8 = before.regs.get .rsp - 64 := by
    have kept : args.regs.get .rsp = allocated.regs.get .rsp := by
      simp [args, encodeArgs, linkedRegMove, Regs.get_set_ne]
    change args.regs.get .rsp - 8 = _
    rw [kept]
    change (state.regs.set .rsp (state.regs.get .rsp - 8)).get .rsp - 8 = _
    rw [Regs.get_set_same, cursor, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have safely : canonical (base + 0x280) = true := by
    apply native.canonicalFootprint
    exact ⟨place.code, by simp, code_address entry.2.2.1.1
      (Nat.lt_of_lt_of_le (by decide +kernel) native.codeSize)⟩
  have destination : args.rip + BitVec.ofNat 64 5 + BitVec.ofInt 64 (-0x13f) = base + 0x280 := by
    simp [args, encodeArgs, linkedRegMove, BitVec.add_assoc] <;> rfl
  have callSem : X86.step ⟨enterMeasure.operation, 5⟩ args = ready := by
    change X86.step ⟨.call (.rel (BitVec.ofInt 64 (-0x13f))), 5⟩ args = _
    rw [step_call_rel _ (by exact live) (by rwa [destination]), destination]
    change { args with
      regs := args.regs.set .rsp (args.regs.get .rsp - 8)
      rip := base + 0x280
      mem := args.mem.writeSize .q (args.regs.get .rsp - 8) (args.rip + BitVec.ofNat 64 5) } = _
    have link : args.rip + BitVec.ofNat 64 5 = base + 0x3bf := by
      simp [args, encodeArgs, linkedRegMove, BitVec.add_assoc]
    rw [stack, link]
    rfl
  have callStep := stepLoaded_of_image (state := args) loaded rfl
    (show imageDecode 0x3ba = some (enterMeasure, 5) by decide +kernel) live (allowed := permits authority)
    (by
      change (permits authority ⟨.fetch, base + 0x3ba, 5⟩ &&
        (permits authority ⟨.write, args.regs.get .rsp - 8, 8⟩ && true)) = true
      rw [stack, show permits authority ⟨.fetch, base + 0x3ba, 5⟩ = true from fetch _ _ (by decide +kernel),
        show permits authority ⟨.write, before.regs.get .rsp - 64, 8⟩ = true from
          encode_stack_write entry (delta := 64) (by decide)]
      rfl)
    (by rw [callSem]; exact live)
  rw [callSem] at callStep
  have codeReady : ImageLoaded base ready.mem :=
    imagePreserved_word_store entry.2.2.1.1 native.codeSize loaded
      (fun lane h => encode_stack_disjoint_code entry (delta := 64) (by decide) h)
  obtain ⟨out, tail, later, fields⟩ := continues codeReady
  refine ⟨out, [observation alignEncode 4 state,
    observation (.move .q (.reg .r12) (.reg .rdi)) 3 allocated,
    observation (.move .q (.reg .rbx) (.reg .rsi)) 3 i,
    observation (.move .q (.reg .rbp) (.reg .rdx)) 3 d,
    observation (.move .q (.reg .r13) (.reg .rcx)) 3 s,
    observation enterMeasure 5 args], tail, ?_, ?_, ?_, fields⟩
  · have atSP : allocated.regs.get .rsp = before.regs.get .rsp - 56 := by
      simp [allocated, encodeAlloc, Regs.get_set_same, cursor, BitVec.sub_sub]
    simp [encodeSetupTrace, observation, traceMark, stackEvent, pc, cursor,
      allocated, i, d, s, args, encodeArgs, encodeAlloc, linkedRegMove, Regs.get_set_ne,
      Regs.get_set_same, alignEncode, enterMeasure, BitVec.sub_sub, base] <;> rfl
  · intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact encoder_entry_observation (off := 0x3aa) (pc) (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3ae) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3b1) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3b4) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3b7) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3ba) rfl (by decide +kernel) (by decide +kernel) (by decide)
  · exact runUntilReturn_prepend align (.inl (by decide))
      (runUntilReturn_prepend first (.inl (by decide))
        (runUntilReturn_prepend second (.inl (by decide))
          (runUntilReturn_prepend third (.inl (by decide))
            (runUntilReturn_prepend fourth (.inl (by decide))
              (runUntilReturn_prepend callStep (.inl (by decide)) later)))))

/-- The encoder allocates alignment room, copies the four arguments,
and executes the actual relative call into measurement. -/
theorem encode_prepare_measure
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (entry : Entry target .encode call place authority before)
    (loaded : ImageLoaded place.code.base (encodePushSix place.code.base before).mem)
    (continues : ImageLoaded place.code.base (encodeMeasureReady place.code.base before).mem →
      ∃ out tail, runUntilReturn place.code.base (permits authority) sequential fuel 1 (tick + 6)
        (encodeMeasureReady place.code.base before) = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = encodeSetupTrace place.code.base (before.regs.get .rsp) ∧
      (∀ e ∈ head, EncoderEventSite place.code.base e) ∧ runUntilReturn place.code.base (permits authority) sequential
      (fuel + 6) 0 tick (encodePushSix place.code.base before) = some (out, head ++ tail) ∧ post out tail :=
  encode_prepare_measure_core entry loaded rfl entry.2.2.2.2.live (encode_push_six_cursor _ _) continues

end Rlp.X86_64
