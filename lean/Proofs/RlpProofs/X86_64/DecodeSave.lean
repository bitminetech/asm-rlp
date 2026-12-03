import RlpProofs.X86_64.DecodeStack
import RlpProofs.X86_64.EncodeSaveBlock

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

def decodeSaveTrace (base sp : Val) : List Event :=
  [stackEvent sp (traceMark base 0x0 1 [⟨.write, sp-8, 8⟩]),
   stackEvent (sp-8) (traceMark base 0x1 1 [⟨.write, sp-16, 8⟩]),
   stackEvent (sp-16) (traceMark base 0x2 2 [⟨.write, sp-24, 8⟩]),
   stackEvent (sp-24) (traceMark base 0x4 2 [⟨.write, sp-32, 8⟩]),
   stackEvent (sp-32) (traceMark base 0x6 2 [⟨.write, sp-40, 8⟩]),
   stackEvent (sp-40) (traceMark base 0x8 2 [⟨.write, sp-48, 8⟩])]

private theorem pushed_cursor (base : Val) (offset width : Nat) (reg : GPR) (state : Cpu) :
    (pushed base offset width reg state).regs.get .rsp = state.regs.get .rsp - 8 :=
  Regs.get_set_same state.regs .rsp _

private theorem pushed_other (base : Val) (offset width : Nat) (reg : GPR) (state : Cpu) {q : GPR}
    (different : q ≠ .rsp) :
    (pushed base offset width reg state).regs.get q = state.regs.get q :=
  Regs.get_set_ne _ _ _ _ different.symm

def decodePushOne (base : Val) (before : Cpu) : Cpu := pushed base 0x0 1 .rbx before
def decodePushTwo (base : Val) (before : Cpu) : Cpu := pushed base 0x1 1 .rbp (decodePushOne base before)
def decodePushThree (base : Val) (before : Cpu) : Cpu := pushed base 0x2 2 .r12 (decodePushTwo base before)
def decodePushFour (base : Val) (before : Cpu) : Cpu := pushed base 0x4 2 .r13 (decodePushThree base before)
def decodePushFive (base : Val) (before : Cpu) : Cpu := pushed base 0x6 2 .r14 (decodePushFour base before)
def decodePushSix (base : Val) (before : Cpu) : Cpu := pushed base 0x8 2 .r15 (decodePushFive base before)

theorem decode_push_six_register (base : Val) (before : Cpu) {reg : GPR} (different : reg ≠ .rsp) :
    (decodePushSix base before).regs.get reg = before.regs.get reg := by
  simp [decodePushSix, decodePushFive, decodePushFour, decodePushThree, decodePushTwo, decodePushOne,
    pushed_other, different]

theorem decode_push_six_cursor (base : Val) (before : Cpu) :
    (decodePushSix base before).regs.get .rsp = before.regs.get .rsp - 48 := by
  simp [decodePushSix, decodePushFive, decodePushFour, decodePushThree,
    decodePushTwo, decodePushOne, pushed_cursor, BitVec.sub_sub]

set_option maxRecDepth 12000 in
/-- Retire the six real register saves at the linked decoder entry. -/
theorem decode_save_block
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    {fuel tick depth : Nat} {post : Cpu → List Event → Prop}
    (entry : Entry target .decode call place authority before)
    (continues : ImageLoaded place.code.base (decodePushSix place.code.base before).mem →
      ∃ out tail, runUntilReturn place.code.base (permits authority) sequential fuel depth (tick + 6)
        (decodePushSix place.code.base before) = some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = decodeSaveTrace place.code.base (before.regs.get .rsp) ∧
      runUntilReturn place.code.base (permits authority) sequential
      (fuel + 6) depth tick before = some (out, head ++ tail) ∧ post out tail := by
  let base := place.code.base
  let sp := before.regs.get .rsp
  let one := decodePushOne base before
  let two := decodePushTwo base before
  let three := decodePushThree base before
  let four := decodePushFour base before
  let five := decodePushFive base before
  have native := entry.2.2.2.2
  have found : before.rip = base + BitVec.ofNat 64 0x0 := by
    have kind := entry.1
    exact (show before.rip = base + BitVec.ofNat 64 (routine (function call)).offset from native.pc).trans
      (congrArg (fun f => base + BitVec.ofNat 64 (routine f).offset) kind)
  have sp1 : one.regs.get .rsp - 8 = sp - BitVec.ofNat 64 16 := by
    simp [one, decodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp2 : two.regs.get .rsp - 8 = sp - BitVec.ofNat 64 24 := by
    simp [two, decodePushTwo, decodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp3 : three.regs.get .rsp - 8 = sp - BitVec.ofNat 64 32 := by
    simp [three, decodePushThree, decodePushTwo, decodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp4 : four.regs.get .rsp - 8 = sp - BitVec.ofNat 64 40 := by
    simp [four, decodePushFour, decodePushThree, decodePushTwo, decodePushOne, pushed_cursor, sp, BitVec.sub_sub]
  have sp5 : five.regs.get .rsp - 8 = sp - BitVec.ofNat 64 48 := by
    simp [five, decodePushFive, decodePushFour, decodePushThree, decodePushTwo, decodePushOne,
      pushed_cursor, sp, BitVec.sub_sub]
  have valid := entry.2.2.1.1
  have grant (off width : Nat) (bounds : off + width ≤ image.size) :
      permits authority ⟨.fetch, base + BitVec.ofNat 64 off, width⟩ = true :=
    decode_grants_fetch entry bounds
  obtain ⟨first, code1⟩ := push_word_loaded
    (show imageDecode 0x0 = some (.push .rbx, 1) by decide +kernel) found native.codeSize valid native.loaded native.live
    (by rw [found]; exact grant _ _ (by decide +kernel))
    (decode_stack_write entry (delta := 8) (by decide))
    (fun lane inside => decode_stack_disjoint_code entry (delta := 8) (by decide) inside)
  obtain ⟨second, code2⟩ := push_word_loaded
    (show imageDecode 0x1 = some (.push .rbp, 1) by decide +kernel) (state := one) rfl native.codeSize valid code1 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp1]; exact decode_stack_write entry (by decide))
    (by intro lane inside; rw [sp1]; exact decode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨third, code3⟩ := push_word_loaded
    (show imageDecode 0x2 = some (.push .r12, 2) by decide +kernel) (state := two) rfl native.codeSize valid code2 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp2]; exact decode_stack_write entry (by decide))
    (by intro lane inside; rw [sp2]; exact decode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨fourth, code4⟩ := push_word_loaded
    (show imageDecode 0x4 = some (.push .r13, 2) by decide +kernel) (state := three) rfl native.codeSize valid code3 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp3]; exact decode_stack_write entry (by decide))
    (by intro lane inside; rw [sp3]; exact decode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨fifth, code5⟩ := push_word_loaded
    (show imageDecode 0x6 = some (.push .r14, 2) by decide +kernel) (state := four) rfl native.codeSize valid code4 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp4]; exact decode_stack_write entry (by decide))
    (by intro lane inside; rw [sp4]; exact decode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨sixth, code6⟩ := push_word_loaded
    (show imageDecode 0x8 = some (.push .r15, 2) by decide +kernel) (state := five) rfl native.codeSize valid code5 native.live
    (grant _ _ (by decide +kernel))
    (by rw [sp5]; exact decode_stack_write entry (by decide))
    (by intro lane inside; rw [sp5]; exact decode_stack_disjoint_code entry (by decide) inside)
  obtain ⟨out, tail, run, fields⟩ := continues code6
  refine ⟨out, [observation (.push .rbx) 1 before, observation (.push .rbp) 1 one,
    observation (.push .r12) 2 two, observation (.push .r13) 2 three, observation (.push .r14) 2 four,
    observation (.push .r15) 2 five], tail, ?_, ?_, fields⟩
  · simp [decodeSaveTrace, observation, stackEvent, traceMark, Form.accesses, found,
      one, two, three, four, five, decodePushOne, decodePushTwo, decodePushThree, decodePushFour,
      decodePushFive, pushed, Regs.get_set_same, BitVec.sub_sub, base]
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide))
        (runUntilReturn_prepend third (.inl (by decide))
          (runUntilReturn_prepend fourth (.inl (by decide))
            (runUntilReturn_prepend fifth (.inl (by decide))
              (runUntilReturn_prepend sixth (.inl (by decide)) run)))))

end Rlp.X86_64
