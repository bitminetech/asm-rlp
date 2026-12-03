import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private def leafLengthSlot : Ea := { base := some .r10, disp := 16 }
private def leafOffsetSlot : Ea := { base := some .r10, disp := 8 }

def leafInputShape (base row : Val) : List Event :=
  [traceMark base 0x438 4 [⟨.read,row+16,8⟩], traceMark base 0x43c 4 [⟨.read,row+8,8⟩],
   traceMark base 0x440 3, traceMark base 0x443 4, traceMark base 0x447 2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- Read the exact native leaf length and source offset. A singleton enters
the byte-sampling branch. All other lengths enter the prefix classifier. -/
theorem encode_leaf_input
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick len off : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x438) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (lengthWord : WordAt state.mem.read (state.regs.get .r10) 16 len)
    (offsetWord : WordAt state.mem.read (state.regs.get .r10) 8 off)
    (safe : canonical (base + 0x45e) = true)
    (fetch : ∀ row ∈ [(0x438, 4), (0x43c, 4), (0x440, 3), (0x443, 4), (0x447, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (readLen : allowed ⟨.read, state.regs.get .r10 + 16, 8⟩ = true)
    (readOff : allowed ⟨.read, state.regs.get .r10 + 8, 8⟩ = true)
    (continues : ∀ next, next.rip = (if len = 1 then base + 0x449 else base + 0x45e) →
      next.ms = none → next.mem = state.mem →
      next.regs.get .r9 = BitVec.ofNat 64 len →
      next.regs.get .rsi = state.regs.get .rbx + BitVec.ofNat 64 off →
      (∀ r, r ≠ .r9 → r ≠ .rsi → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 5) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 5 ∧
      head = (leafInputShape base (state.regs.get .r10)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 5) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let length := linkedWordLoad base 0x43c .r9 (state.regs.get .r10 + 16) state
  let offset := linkedWordLoad base 0x440 .rsi (state.regs.get .r10 + 8) length
  let pointer := addedReg base 0x443 .rsi .rbx offset
  let checked := immediateState base 0x447 .cmp .r9 1 pointer
  let regular := decide (len ≠ 1)
  let next := linkedBranchResult base 0x449 0x45e regular checked
  have storedLength : state.mem.readSize .q (state.regs.get .r10 + 16#64) = BitVec.ofNat 64 len :=
    read_word_at lengthWord
  have storedOffset : state.mem.readSize .q (state.regs.get .r10 + 8#64) = BitVec.ofNat 64 off :=
    read_word_at offsetWord
  have regLen : pointer.regs.get .r9 = BitVec.ofNat 64 len := by
    simp [pointer, addedReg, offset, length, linkedWordLoad, Regs.get_set_same, Regs.get_set_ne, storedLength]
  have cond : Cc.ne.eval checked.flags = regular := by
    change Cc.ne.eval (Flags.sub .q (pointer.regs.get .r9) 1 pointer.flags) = regular
    rw [flags_cmp_ne, regLen]
    have fits : len < 2^64 := lengthWord.1
    have same : (BitVec.ofNat 64 len = 1#64) ↔ len = 1 := by
      constructor
      · intro eq
        have compare := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at compare
        exact compare
      · intro eq
        subst len
        rfl
    simp [regular, same]
  have endpoint : next.rip = (if len = 1 then base + 0x449 else base + 0x45e) := by
    simp [next, linkedBranchResult, regular]
    split <;> rfl
  have a := linked_load_word
    (show imageDecode 0x438 = some (.move .q (.reg .r9) (.mem leafLengthSlot), 4) by decide +kernel)
    pc image live rfl (by simp [leafLengthSlot, Ea.addr, Ea.offset]) (pc.symm ▸ fetch (0x438, 4) (by simp)) readLen
  have b := linked_load_word
    (show imageDecode 0x43c = some (.move .q (.reg .rsi) (.mem leafOffsetSlot), 4) by decide +kernel)
    (state := length) rfl image live rfl (by simp [leafOffsetSlot, Ea.addr, Ea.offset, length, linkedWordLoad,
      Regs.get_set_ne]) (fetch (0x43c, 4) (by simp)) readOff
  have c := linked_add_regs
    (show imageDecode 0x440 = some (.binary .add .q (.reg .rsi) (.reg .rbx), 3) by decide +kernel)
    (state := offset) rfl image live (fetch (0x440, 3) (by simp))
  have d := linked_imm (op := .cmp)
    (show imageDecode 0x443 = some (.binary .cmp .q (.reg .r9) (.imm 1), 4) by decide +kernel)
    (state := pointer) rfl image live (fetch (0x443, 4) (by simp))
  have e := linked_branch
    (show imageDecode 0x447 = some (.branch .ne 0x15, 2) by decide +kernel)
    (state := checked) rfl image live cond (yes := 0x45e) (by decide +kernel)
    (fun _ => safe) (fetch (0x447, 2) (by simp))
  obtain ⟨out, tail, run, fields⟩ := continues next endpoint live rfl regLen
    (by simp [next, linkedBranchResult, checked, immediateState, ImmediateOp.regs, pointer, addedReg,
      offset, length, linkedWordLoad, Regs.get_set_ne, Regs.get_set_same, storedOffset] <;> exact BitVec.add_comm _ _)
    (by
      intro r notLength notSource
      simp [next, linkedBranchResult, checked, immediateState, ImmediateOp.regs, pointer, addedReg,
        offset, length, linkedWordLoad, Regs.get_set_ne, notSource.symm, notLength.symm])
    (by rfl)
  exact ⟨out, [observation (.move .q (.reg .r9) (.mem leafLengthSlot)) 4 state,
      observation (.move .q (.reg .rsi) (.mem leafOffsetSlot)) 4 length,
      observation (.binary .add .q (.reg .rsi) (.reg .rbx)) 3 offset,
      observation (.binary .cmp .q (.reg .r9) (.imm 1)) 4 pointer,
      observation (.branch .ne 0x15) 2 checked], tail, rfl,
    by simp [leafInputShape, traceMark, stackEvent, observation, pc, length, offset, pointer, checked,
      leafLengthSlot, leafOffsetSlot, Ea.addr, Ea.offset, linkedWordLoad, addedReg, immediateState,
      ImmediateOp.regs, Regs.get_set_ne, Size.bytes],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide))
          (runUntilReturn_prepend d (.inl (by decide))
            (runUntilReturn_prepend e (.inl (by decide)) run)))), fields⟩

end Rlp.X86_64
