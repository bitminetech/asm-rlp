import RlpProofs.X86_64.EncodePrologueTrace
import RlpProofs.X86_64.EncodeSites
import RlpProofs.X86_64.EncodeOuterStack

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

def pushed (base : Val) (offset width : Nat) (reg : GPR) (state : Cpu) : Cpu :=
  let address := state.regs.get .rsp - 8
  {state with
    regs := state.regs.set .rsp address
    rip := base + BitVec.ofNat 64 (offset + width)
    mem := state.mem.writeSize .q address (state.regs.get reg)}

theorem push_word_loaded {code : Region} {state : Cpu} {allowed : Access → Bool}
    {offset width : Nat} {reg : GPR}
    (decode : imageDecode offset = some (.push reg, width))
    (pc : state.rip = code.base + BitVec.ofNat 64 offset)
    (imageFits : image.size ≤ code.bytes) (valid : code.Valid)
    (loaded : ImageLoaded code.base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true)
    (write : allowed ⟨.write, state.regs.get .rsp - 8, 8⟩ = true)
    (outside : ∀ lane < 8, ¬ code.Contains (state.regs.get .rsp - 8 + BitVec.ofNat 64 lane)) :
    stepLoaded code.base allowed state =
      some (.push reg, observation (.push reg) width state, pushed code.base offset width reg state) ∧
      ImageLoaded code.base (pushed code.base offset width reg state).mem := by
  have semantics : X86.step ⟨(Form.push reg).operation, width⟩ state =
      pushed code.base offset width reg state := by
    change X86.step ⟨.push .q (.reg reg), width⟩ state = _
    rw [step_push_reg .q reg live]
    simp [pushed, pc, BitVec.add_assoc, BitVec.ofNat_add, Cpu.getReg]
  refine ⟨?_, imagePreserved_word_store valid imageFits loaded outside⟩
  have step := stepLoaded_of_image loaded pc decode live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, width⟩ && (allowed ⟨.write, state.regs.get .rsp - 8, 8⟩ && true)) = true
      rw [fetch, write]
      rfl)
    (by rw [semantics]; exact live)
  rwa [semantics] at step

private theorem pushed_cursor (base : Val) (offset width : Nat) (reg : GPR) (state : Cpu) :
    (pushed base offset width reg state).regs.get .rsp = state.regs.get .rsp - 8 :=
  Regs.get_set_same state.regs .rsp _

private theorem pushed_other (base : Val) (offset width : Nat) (reg : GPR) (state : Cpu) {q : GPR}
    (different : q ≠ .rsp) :
    (pushed base offset width reg state).regs.get q = state.regs.get q :=
  Regs.get_set_ne _ _ _ _ different.symm

def encodePushOne (base : Val) (before : Cpu) : Cpu := pushed base 0x3a0 1 .rbx before
def encodePushTwo (base : Val) (before : Cpu) : Cpu := pushed base 0x3a1 1 .rbp (encodePushOne base before)
def encodePushThree (base : Val) (before : Cpu) : Cpu := pushed base 0x3a2 2 .r12 (encodePushTwo base before)
def encodePushFour (base : Val) (before : Cpu) : Cpu := pushed base 0x3a4 2 .r13 (encodePushThree base before)
def encodePushFive (base : Val) (before : Cpu) : Cpu := pushed base 0x3a6 2 .r14 (encodePushFour base before)
def encodePushSix (base : Val) (before : Cpu) : Cpu := pushed base 0x3a8 2 .r15 (encodePushFive base before)

theorem encode_push_six_register (base : Val) (before : Cpu) {reg : GPR} (different : reg ≠ .rsp) :
    (encodePushSix base before).regs.get reg = before.regs.get reg := by
  simp [encodePushSix, encodePushFive, encodePushFour, encodePushThree, encodePushTwo, encodePushOne,
    pushed_other, different]

theorem encode_push_six_cursor (base : Val) (before : Cpu) :
    (encodePushSix base before).regs.get .rsp = before.regs.get .rsp - 48 := by
  simp [encodePushSix, encodePushFive, encodePushFour, encodePushThree,
    encodePushTwo, encodePushOne, pushed_cursor, BitVec.sub_sub]

set_option maxRecDepth 12000 in
/-- Retire the six real register saves at the linked encoder entry. -/
theorem encode_save_block
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    {fuel tick depth : Nat} {post : Cpu → List Event → Prop}
    (entry : Entry target .encode call place authority before)
    (continues : ImageLoaded place.code.base (encodePushSix place.code.base before).mem →
      ∃ out tail, runUntilReturn place.code.base (permits authority) sequential fuel depth (tick + 6)
        (encodePushSix place.code.base before) = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = encodeSaveTrace place.code.base (before.regs.get .rsp) ∧
      (∀ e ∈ head, EncoderEventSite place.code.base e) ∧ runUntilReturn place.code.base (permits authority) sequential
      (fuel + 6) depth tick before = some (out, head ++ tail) ∧ post out tail := by
  let base := place.code.base
  let sp := before.regs.get .rsp
  let one := encodePushOne base before
  let two := encodePushTwo base before
  let three := encodePushThree base before
  let four := encodePushFour base before
  let five := encodePushFive base before
  have native := entry.2.2.2.2
  have found : before.rip = base + BitVec.ofNat 64 0x3a0 := by
    have kind := entry.1
    exact (show before.rip = base + BitVec.ofNat 64 (routine (function call)).offset from native.pc).trans
      (congrArg (fun f => base + BitVec.ofNat 64 (routine f).offset) kind)
  have sp1 : one.regs.get .rsp - 8 = sp - BitVec.ofNat 64 16 := by
    simp [one, encodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp2 : two.regs.get .rsp - 8 = sp - BitVec.ofNat 64 24 := by
    simp [two, encodePushTwo, encodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp3 : three.regs.get .rsp - 8 = sp - BitVec.ofNat 64 32 := by
    simp [three, encodePushThree, encodePushTwo, encodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp4 : four.regs.get .rsp - 8 = sp - BitVec.ofNat 64 40 := by
    simp [four, encodePushFour, encodePushThree, encodePushTwo, encodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp5 : five.regs.get .rsp - 8 = sp - BitVec.ofNat 64 48 := by
    simp [five, encodePushFive, encodePushFour, encodePushThree, encodePushTwo, encodePushOne,
      pushed_cursor, sp, BitVec.sub_sub]
  have valid := entry.2.2.1.1
  have grant (off width : Nat) (bounds : off + width ≤ image.size) :
      permits authority ⟨.fetch, base + BitVec.ofNat 64 off, width⟩ = true :=
    encode_grants_fetch entry bounds
  obtain ⟨first, code1⟩ := push_word_loaded
    (show imageDecode 0x3a0 = some (.push .rbx, 1) by decide +kernel) found native.codeSize valid native.loaded native.live
    (by rw [found]; exact grant _ _ (by decide +kernel))
    (encode_stack_write entry (delta := 8) (by decide))
    (fun lane inside => encode_stack_disjoint_code entry (delta := 8) (by decide) inside)
  obtain ⟨second, code2⟩ := push_word_loaded
    (show imageDecode 0x3a1 = some (.push .rbp, 1) by decide +kernel) (state := one) rfl native.codeSize valid code1 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp1]; exact encode_stack_write entry (by decide))
    (by intro lane inside; rw [sp1]; exact encode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨third, code3⟩ := push_word_loaded
    (show imageDecode 0x3a2 = some (.push .r12, 2) by decide +kernel) (state := two) rfl native.codeSize valid code2 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp2]; exact encode_stack_write entry (by decide))
    (by intro lane inside; rw [sp2]; exact encode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨fourth, code4⟩ := push_word_loaded
    (show imageDecode 0x3a4 = some (.push .r13, 2) by decide +kernel) (state := three) rfl native.codeSize valid code3 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp3]; exact encode_stack_write entry (by decide))
    (by intro lane inside; rw [sp3]; exact encode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨fifth, code5⟩ := push_word_loaded
    (show imageDecode 0x3a6 = some (.push .r14, 2) by decide +kernel) (state := four) rfl native.codeSize valid code4 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp4]; exact encode_stack_write entry (by decide))
    (by intro lane inside; rw [sp4]; exact encode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨sixth, code6⟩ := push_word_loaded
    (show imageDecode 0x3a8 = some (.push .r15, 2) by decide +kernel) (state := five) rfl native.codeSize valid code5 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp5]; exact encode_stack_write entry (by decide))
    (by intro lane inside; rw [sp5]; exact encode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨out, tail, run, fields⟩ := continues code6
  refine ⟨out, [observation (.push .rbx) 1 before, observation (.push .rbp) 1 one,
    observation (.push .r12) 2 two, observation (.push .r13) 2 three, observation (.push .r14) 2 four,
    observation (.push .r15) 2 five], tail, ?_, ?_, ?_, fields⟩
  · simp [encodeSaveTrace, observation, stackEvent, traceMark, Form.accesses, found,
      one, two, three, four, five, encodePushOne, encodePushTwo, encodePushThree, encodePushFour,
      encodePushFive, pushed, Regs.get_set_same, BitVec.sub_sub, base]
  · intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact encoder_entry_observation (off := 0x3a0) (found) (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3a1) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3a2) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3a4) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3a6) rfl (by decide +kernel) (by decide +kernel) (by decide)
    · exact encoder_entry_observation (off := 0x3a8) rfl (by decide +kernel) (by decide +kernel) (by decide)
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide))
        (runUntilReturn_prepend third (.inl (by decide))
          (runUntilReturn_prepend fourth (.inl (by decide))
            (runUntilReturn_prepend fifth (.inl (by decide))
              (runUntilReturn_prepend sixth (.inl (by decide)) run)))))

end Rlp.X86_64
