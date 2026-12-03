import RlpProofs.X86_64.CallContinuation
import RlpProofs.X86_64.MeasureTraceShape
import RlpProofs.X86_64.Layout
import X86.Theorems

namespace Rlp.X86_64

open X86 Crypto.Baseline

/-- Storing a stack word outside the code grant preserves every linked
instruction byte. -/
theorem imagePreserved_word_store {code : Region} {mem : Mem} {address value : Val}
    (valid : code.Valid) (size : image.size ≤ code.bytes) (loaded : ImageLoaded code.base mem)
    (away : ∀ lane < 8, ¬ code.Contains (address + BitVec.ofNat 64 lane)) :
    ImageLoaded code.base (mem.writeSize .q address value) := by
  intro site member
  rw [← loaded site member]
  obtain ⟨routine, _, belongs⟩ := List.mem_flatMap.mp member
  have within := (site_checked belongs).1
  unfold Site.next at within
  apply Array.ext
  · simp [readBytes]
  · intro writeLane changed original
    simp only [readBytes, Array.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    apply writeN_frame
    intro lane packed equality
    apply away lane packed
    rw [equality, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply code_address valid
    have inside : writeLane < site.length := by simpa [readBytes] using changed
    omega

private def saveB : Form := .push .rbx
private def saveP : Form := .push .rbp
private def alignCall : Form := .binary .sub .q (.reg .rsp) (.imm 8)
private def saveScratchArg : Form := .move .q (.reg .rbx) (.reg .rdx)
private def saveOutputArg : Form := .move .q (.reg .rbp) (.reg .rcx)
private def enterMeasure : Form := .call (BitVec.ofInt 64 (-0xf1))

@[simp] theorem wrapper_push_accesses (state : Cpu) (width : Nat) (r : GPR) :
    (Form.push r).accesses width state = [⟨.write, state.regs.get .rsp - 8, 8⟩] := rfl

@[simp] theorem wrapper_call_accesses (state : Cpu) (width : Nat) (d : Val) :
    (Form.call d).accesses width state = [⟨.write, state.regs.get .rsp - 8, 8⟩] := rfl

def stackEvent (sp : Val) (event : Event) : Event := { event with sp := sp }

def encodeSizePrologueTrace (base sp : Val) : List Event :=
  [stackEvent sp (traceMark base 0x360 1 [⟨.write, sp - 8, 8⟩]),
   stackEvent (sp - 8) (traceMark base 0x361 1 [⟨.write, sp - 16, 8⟩]),
   stackEvent (sp - 16) (traceMark base 0x362 4),
   stackEvent (sp - 24) (traceMark base 0x366 3),
   stackEvent (sp - 24) (traceMark base 0x369 3),
   stackEvent (sp - 24) (traceMark base 0x36c 5 [⟨.write, sp - 32, 8⟩])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
/-- The six native prologue instructions save both callee registers, align
RSP, retain the scratch and output pointers, and call linked measure. -/
theorem encode_size_call_measure {code : Region} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x360) (live : state.ms = none)
    (valid : code.Valid) (fitsCode : image.size ≤ code.bytes) (loaded : ImageLoaded code.base state.mem)
    (safe : canonical (code.base + 0x280) = true)
    (fetch : ∀ row ∈ [(0x360, 1), (0x361, 1), (0x362, 4), (0x366, 3), (0x369, 3), (0x36c, 5)],
      allowed ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (write : ∀ delta ∈ [8, 16, 32], allowed ⟨.write, state.regs.get .rsp - BitVec.ofNat 64 delta, 8⟩ = true)
    (outside : ∀ delta ∈ [8, 16, 32], ∀ lane < 8,
      ¬ code.Contains (state.regs.get .rsp - BitVec.ofNat 64 delta + BitVec.ofNat 64 lane))
    (continues : ∀ ready : Cpu, ready.rip = code.base + 0x280 → ready.ms = none →
      ImageLoaded code.base ready.mem →
      ready.regs.get .rsp = state.regs.get .rsp - 32 →
      ready.regs.get .rbx = state.regs.get .rdx →
      ready.regs.get .rbp = state.regs.get .rcx →
      (∀ r, r ≠ .rsp → r ≠ .rbx → r ≠ .rbp → ready.regs.get r = state.regs.get r) →
      ready.mem = ((state.mem.writeSize .q (state.regs.get .rsp - 8) (state.regs.get .rbx)).writeSize
        .q (state.regs.get .rsp - 16) (state.regs.get .rbp)).writeSize .q
          (state.regs.get .rsp - 32) (code.base + 0x371) →
      ready.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 1 (tick + 6) ready =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length = 6 ∧
      runUntilReturn code.base allowed sequential (fuel + 6) 0 tick state = some (out, head ++ tail) ∧
      post out tail ∧ head = encodeSizePrologueTrace code.base (state.regs.get .rsp) := by
  let stack := state.regs.get .rsp
  let memOne := state.mem.writeSize .q (stack - 8) (state.regs.get .rbx)
  let memTwo := memOne.writeSize .q (stack - 16) (state.regs.get .rbp)
  let memSix := memTwo.writeSize .q (stack - 32) (code.base + 0x371)
  let one : Cpu := { state with mem := memOne, regs := state.regs.set .rsp (stack - 8), rip := code.base + 0x361 }
  let two : Cpu := { state with mem := memTwo, regs := state.regs.set .rsp (stack - 16), rip := code.base + 0x362 }
  let three : Cpu := { two with
    regs := state.regs.set .rsp (stack - 24)
    flags := Flags.sub .q (stack - 16) 8 state.flags
    rip := code.base + 0x366 }
  let four : Cpu := { three with regs := three.regs.set .rbx (state.regs.get .rdx), rip := code.base + 0x369 }
  let five : Cpu := { four with regs := four.regs.set .rbp (state.regs.get .rcx), rip := code.base + 0x36c }
  let six : Cpu := { five with mem := memSix, regs := five.regs.set .rsp (stack - 32), rip := code.base + 0x280 }
  have sem0 : X86.step ⟨saveB.operation, 1⟩ state = one := by
    change X86.step ⟨.push .q (.reg .rbx), 1⟩ state = _
    rw [step_push_reg .q .rbx live]
    simp [one, memOne, stack, pc, Cpu.getReg, BitVec.add_assoc] <;> rfl
  have sem1 : X86.step ⟨saveP.operation, 1⟩ one = two := by
    change X86.step ⟨.push .q (.reg .rbp), 1⟩ one = _
    rw [step_push_reg .q .rbp (by exact live)]
    simp [one, two, memTwo, memOne, stack, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc, BitVec.sub_sub] <;> rfl
  have sem2 : X86.step ⟨alignCall.operation, 4⟩ two = three := by
    change X86.step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ two = _
    rw [step_sub_reg_imm .q .rsp 8 (by exact live)]
    simp [two, three, stack, Cpu.getReg, Flags.subResult, BitVec.add_assoc, BitVec.sub_sub] <;> rfl
  have sem3 : X86.step ⟨saveScratchArg.operation, 3⟩ three = four := by
    change X86.step ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩ three = _
    rw [step_mov_reg_reg .q .rbx .rdx (by exact live)]
    simp [three, four, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc]
  have sem4 : X86.step ⟨saveOutputArg.operation, 3⟩ four = five := by
    change X86.step ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩ four = _
    rw [step_mov_reg_reg .q .rbp .rcx (by exact live)]
    simp [three, four, five, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc]
  have target : five.rip + BitVec.ofNat 64 5 + BitVec.ofInt 64 (-0xf1) = code.base + 0x280 := by
    simp [five, BitVec.add_assoc]
  have sem5 : X86.step ⟨enterMeasure.operation, 5⟩ five = six := by
    change X86.step ⟨.call (.rel (BitVec.ofInt 64 (-0xf1))), 5⟩ five = _
    rw [step_call_rel _ (by exact live) (by rwa [target]), target]
    simp [six, five, four, three, stack, memSix, Regs.get_set_ne, BitVec.add_assoc, BitVec.sub_sub] <;> rfl
  have code1 : ImageLoaded code.base one.mem :=
    imagePreserved_word_store valid fitsCode loaded (outside 8 (by simp))
  have code2 : ImageLoaded code.base two.mem :=
    imagePreserved_word_store valid fitsCode code1 (outside 16 (by simp))
  have code6 : ImageLoaded code.base six.mem :=
    imagePreserved_word_store valid fitsCode code2 (outside 32 (by simp))
  have stage0 := stepLoaded_of_image loaded pc
    (show imageDecode 0x360 = some (saveB, 1) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 1⟩ && (allowed ⟨.write, stack - 8, 8⟩ && true)) = true
      rw [pc, (show allowed ⟨.fetch, code.base + 0x360, 1⟩ = true from fetch (0x360, 1) (by simp)), (show allowed ⟨.write, stack - 8, 8⟩ = true from write 8 (by simp))]
      rfl)
    (by rw [sem0]; exact live)
  have stage1 := stepLoaded_of_image (state := one) code1 rfl
    (show imageDecode 0x361 = some (saveP, 1) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, code.base + 0x361, 1⟩ &&
        (allowed ⟨.write, one.regs.get .rsp - 8, 8⟩ && true)) = true
      have sp : one.regs.get .rsp - 8 = stack - 16 := by
        simp [one, BitVec.sub_sub] <;> rfl
      rw [sp, (show allowed ⟨.fetch, code.base + 0x361, 1⟩ = true from fetch (0x361, 1) (by simp)), (show allowed ⟨.write, stack - 16, 8⟩ = true from write 16 (by simp))]
      rfl)
    (by rw [sem1]; exact live)
  have stage2 := stepLoaded_of_image (state := two) code2 rfl
    (show imageDecode 0x362 = some (alignCall, 4) by decide +kernel) live (allowed := allowed)
    (by exact congrArg (fun b => b && true) (fetch (0x362, 4) (by simp)))
    (by rw [sem2]; exact live)
  have stage3 := stepLoaded_of_image (state := three) code2 rfl
    (show imageDecode 0x366 = some (saveScratchArg, 3) by decide +kernel) live (allowed := allowed)
    (by exact congrArg (fun b => b && true) (fetch (0x366, 3) (by simp)))
    (by rw [sem3]; exact live)
  have stage4 := stepLoaded_of_image (state := four) code2 rfl
    (show imageDecode 0x369 = some (saveOutputArg, 3) by decide +kernel) live (allowed := allowed)
    (by exact congrArg (fun b => b && true) (fetch (0x369, 3) (by simp)))
    (by rw [sem4]; exact live)
  have stage5 := stepLoaded_of_image (state := five) code2 rfl
    (show imageDecode 0x36c = some (enterMeasure, 5) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, code.base + 0x36c, 5⟩ &&
        (allowed ⟨.write, five.regs.get .rsp - 8, 8⟩ && true)) = true
      have sp : five.regs.get .rsp - 8 = stack - 32 := by
        simp [five, four, three, Regs.get_set_ne, BitVec.sub_sub] <;> rfl
      rw [sp, (show allowed ⟨.fetch, code.base + 0x36c, 5⟩ = true from fetch (0x36c, 5) (by simp)), (show allowed ⟨.write, stack - 32, 8⟩ = true from write 32 (by simp))]
      rfl)
    (by rw [sem5]; exact live)
  rw [sem0] at stage0
  rw [sem1] at stage1
  rw [sem2] at stage2
  rw [sem3] at stage3
  rw [sem4] at stage4
  rw [sem5] at stage5
  have keeps (r : GPR) (sp : r ≠ .rsp) (rbx : r ≠ .rbx) (rbp : r ≠ .rbp) :
      six.regs.get r = state.regs.get r := by
    simp [six, five, four, three, Regs.get_set_ne, Ne.symm sp, Ne.symm rbx, Ne.symm rbp]
  obtain ⟨out, tail, later, result⟩ := continues six rfl live code6
    (by simp [six, stack]) (by simp [six, five, four, Regs.get_set_ne])
    (by simp [six, five, Regs.get_set_ne]) keeps rfl rfl
  refine ⟨out, [observation saveB 1 state, observation saveP 1 one, observation alignCall 4 two,
    observation saveScratchArg 3 three, observation saveOutputArg 3 four, observation enterMeasure 5 five],
    tail, rfl, ?_, result, ?_⟩
  · exact runUntilReturn_prepend stage0 (.inl (by decide))
      (runUntilReturn_prepend stage1 (.inl (by decide))
        (runUntilReturn_prepend stage2 (.inl (by decide))
          (runUntilReturn_prepend stage3 (.inl (by decide))
            (runUntilReturn_prepend stage4 (.inl (by decide))
              (runUntilReturn_prepend stage5 (.inl (by decide)) later)))))
  · simp [observation, stackEvent, encodeSizePrologueTrace, traceMark, saveB, saveP, alignCall,
      saveScratchArg, saveOutputArg, enterMeasure, one, two, three, four, five, pc,
      Regs.get_set_same, Regs.get_set_ne, stack, BitVec.sub_sub] <;> rfl

end Rlp.X86_64
