import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Rlp.Layout

private def encodedPayload : Ea := { base := some .r13, disp := 24 }
private def itemTableOffset : Ea := { base := some .r12, disp := 8 }
private def itemTableCount : Ea := { base := some .r12, disp := 16 }
private def sourceDataOffset : Ea := { base := some .rbx, disp := 8 }

def encodeInitShape (base items data : Val) : List Event :=
  [traceMark base 0x3fc 4, traceMark base 0x400 5 [⟨.read,items+8,8⟩],
   traceMark base 0x405 5 [⟨.read,items+16,8⟩], traceMark base 0x40a 3,
   traceMark base 0x40d 4 [⟨.read,data+8,8⟩], traceMark base 0x411 3, traceMark base 0x414 4, traceMark base 0x418 3]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- The actual encoder reads the record and input offsets, then establishes
the forward record cursor and all four working pointers. -/
theorem encode_loop_init
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick iOff dOff count : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x3fc) (live : state.ms = none)
    (image : ImageLoaded base state.mem)
    (itOffset : WordAt state.mem.read (state.regs.get .r12) 8 iOff)
    (itCount : WordAt state.mem.read (state.regs.get .r12) 16 count)
    (srcOffset : WordAt state.mem.read (state.regs.get .rbx) 8 dOff)
    (fetch : ∀ row ∈ [(0x3fc, 4), (0x400, 5), (0x405, 5), (0x40a, 3), (0x40d, 4), (0x411, 3),
      (0x414, 4), (0x418, 3)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (readOffset : allowed ⟨.read, state.regs.get .r12 + 8, 8⟩ = true)
    (readCount : allowed ⟨.read, state.regs.get .r12 + 16, 8⟩ = true)
    (readSource : allowed ⟨.read, state.regs.get .rbx + 8, 8⟩ = true)
    (continues : ∀ next, next.rip = base + 0x41b → next.ms = none → next.mem = state.mem →
      next.regs.get .r12 = state.regs.get .r12 + BitVec.ofNat 64 iOff →
      next.regs.get .rbx = state.regs.get .rbx + BitVec.ofNat 64 dOff →
      next.regs.get .r13 = BitVec.ofNat 64 count →
      next.regs.get .r14 = state.regs.get .r13 + 24 →
      next.regs.get .rbp = state.regs.get .rbp + 8 →
      next.regs.get .r15 = 0 →
      next.regs.get .rsp = state.regs.get .rsp → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 8) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 8 ∧
      head = (encodeInitShape base (state.regs.get .r12) (state.regs.get .rbx)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 8) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let outPtr := leaReg base 0x400 .q .r14 (state.regs.get .r13 + 24) state
  let rowOff := linkedWordLoad base 0x405 .rax (state.regs.get .r12 + 8) outPtr
  let rowCount := linkedWordLoad base 0x40a .r13 (state.regs.get .r12 + 16) rowOff
  let rowPtr := addedReg base 0x40d .r12 .rax rowCount
  let inputOff := linkedWordLoad base 0x411 .rax (state.regs.get .rbx + 8) rowPtr
  let inputPtr := addedReg base 0x414 .rbx .rax inputOff
  let scratchPtr := immediateState base 0x418 .add .rbp 8 inputPtr
  let next := zeroedReg base 0x41b .r15 scratchPtr
  have offsetValue : state.mem.readSize .q (state.regs.get .r12 + 8#64) = BitVec.ofNat 64 iOff :=
    read_word_at itOffset
  have countValue : state.mem.readSize .q (state.regs.get .r12 + 16#64) = BitVec.ofNat 64 count :=
    read_word_at itCount
  have dataValue : state.mem.readSize .q (state.regs.get .rbx + 8#64) = BitVec.ofNat 64 dOff :=
    read_word_at srcOffset
  have a := linked_lea
    (show imageDecode 0x3fc = some (.address .q .r14 encodedPayload, 4) by decide +kernel)
    pc image live rfl (result := state.regs.get .r13 + 24)
    (by simp [encodedPayload, Ea.offset, Cpu.getReg]) (pc.symm ▸ fetch (0x3fc, 4) (by simp))
  have b := linked_load_word
    (show imageDecode 0x400 = some (.move .q (.reg .rax) (.mem itemTableOffset), 5) by decide +kernel)
    (state := outPtr) rfl image live rfl
    (addr := state.regs.get .r12 + 8)
    (by simp [itemTableOffset, Ea.addr, Ea.offset, outPtr, leaReg, Regs.get_set_ne])
    (fetch (0x400, 5) (by simp)) readOffset
  have c := linked_load_word
    (show imageDecode 0x405 = some (.move .q (.reg .r13) (.mem itemTableCount), 5) by decide +kernel)
    (state := rowOff) rfl image live rfl
    (addr := state.regs.get .r12 + 16)
    (by simp [itemTableCount, Ea.addr, Ea.offset, rowOff, linkedWordLoad, outPtr, leaReg, Regs.get_set_ne])
    (fetch (0x405, 5) (by simp)) readCount
  have d := linked_add_regs
    (show imageDecode 0x40a = some (.binary .add .q (.reg .r12) (.reg .rax), 3) by decide +kernel)
    (state := rowCount) rfl image live (fetch (0x40a, 3) (by simp))
  have e := linked_load_word
    (show imageDecode 0x40d = some (.move .q (.reg .rax) (.mem sourceDataOffset), 4) by decide +kernel)
    (state := rowPtr) rfl image live rfl (addr := state.regs.get .rbx + 8)
    (by simp [sourceDataOffset, Ea.addr, Ea.offset, rowPtr, addedReg, rowCount, rowOff, linkedWordLoad,
      outPtr, leaReg, Regs.get_set_ne])
    (fetch (0x40d, 4) (by simp)) readSource
  have f := linked_add_regs
    (show imageDecode 0x411 = some (.binary .add .q (.reg .rbx) (.reg .rax), 3) by decide +kernel)
    (state := inputOff) rfl image live (fetch (0x411, 3) (by simp))
  have g := linked_imm (op := .add)
    (show imageDecode 0x414 = some (.binary .add .q (.reg .rbp) (.imm 8), 4) by decide +kernel)
    (state := inputPtr) rfl image live (fetch (0x414, 4) (by simp))
  have h := linked_zero_reg
    (show imageDecode 0x418 = some (.binary .xor .d (.reg .r15) (.reg .r15), 3) by decide +kernel)
    (state := scratchPtr) rfl image live (fetch (0x418, 3) (by simp))
  obtain ⟨out, tail, run, fields⟩ := continues next rfl live rfl
    (by simp [next, scratchPtr, inputPtr, inputOff, rowPtr, rowCount, rowOff, outPtr, zeroedReg, addedReg,
      immediateState, ImmediateOp.regs, leaReg, linkedWordLoad, Regs.get_set_ne, Regs.get_set_same, offsetValue])
    (by simp [next, scratchPtr, inputPtr, inputOff, rowPtr, rowCount, rowOff, outPtr, zeroedReg, addedReg,
      immediateState, ImmediateOp.regs, leaReg, linkedWordLoad, Regs.get_set_ne, Regs.get_set_same, dataValue])
    (by simp [next, scratchPtr, inputPtr, inputOff, rowPtr, rowCount, rowOff, outPtr, zeroedReg, addedReg,
      immediateState, ImmediateOp.regs, leaReg, linkedWordLoad, Regs.get_set_ne, Regs.get_set_same, countValue])
    (by simp [next, scratchPtr, inputPtr, inputOff, rowPtr, rowCount, rowOff, outPtr, zeroedReg, addedReg,
      immediateState, ImmediateOp.regs, leaReg, linkedWordLoad, Regs.get_set_ne, Regs.get_set_same])
    (by simp [next, scratchPtr, inputPtr, inputOff, rowPtr, rowCount, rowOff, outPtr, zeroedReg, addedReg,
      immediateState, ImmediateOp.regs, leaReg, linkedWordLoad, Regs.get_set_ne, Regs.get_set_same])
    (by simp [next, zeroedReg, Regs.get_set_same])
    (by simp [next, scratchPtr, inputPtr, inputOff, rowPtr, rowCount, rowOff, outPtr, zeroedReg, addedReg,
      immediateState, ImmediateOp.regs, leaReg, linkedWordLoad, Regs.get_set_ne])
    (by simp [next, scratchPtr, inputPtr, inputOff, rowPtr, rowCount, rowOff, outPtr, zeroedReg, addedReg,
      immediateState, ImmediateOp.flags, leaReg, linkedWordLoad, Flags.logic, Flags.add, Flags.fromResult])
  exact ⟨out, [observation (.address .q .r14 encodedPayload) 4 state,
      observation (.move .q (.reg .rax) (.mem itemTableOffset)) 5 outPtr,
      observation (.move .q (.reg .r13) (.mem itemTableCount)) 5 rowOff,
      observation (.binary .add .q (.reg .r12) (.reg .rax)) 3 rowCount,
      observation (.move .q (.reg .rax) (.mem sourceDataOffset)) 4 rowPtr,
      observation (.binary .add .q (.reg .rbx) (.reg .rax)) 3 inputOff,
      observation (.binary .add .q (.reg .rbp) (.imm 8)) 4 inputPtr,
      observation (.binary .xor .d (.reg .r15) (.reg .r15)) 3 scratchPtr], tail, rfl,
    by simp [encodeInitShape, traceMark, stackEvent, observation, pc, itemTableOffset, itemTableCount, sourceDataOffset, Ea.addr, Ea.offset,
      outPtr, rowOff, rowCount, rowPtr, inputOff, inputPtr, scratchPtr, leaReg, linkedWordLoad, addedReg,
      immediateState, ImmediateOp.regs, Regs.get_set_ne, Size.bytes],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide))
          (runUntilReturn_prepend d (.inl (by decide))
            (runUntilReturn_prepend e (.inl (by decide))
              (runUntilReturn_prepend f (.inl (by decide))
                (runUntilReturn_prepend g (.inl (by decide))
                  (runUntilReturn_prepend h (.inl (by decide)) run))))))), fields⟩

end Rlp.X86_64
