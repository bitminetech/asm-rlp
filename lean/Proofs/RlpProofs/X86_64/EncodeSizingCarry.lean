import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private def rootSlot : Ea := { base := some .rbp, disp := 8 }

def encodeCarryShape (base scratch : Val) : List Event :=
  [traceMark base 0x3c8 4 [⟨.read,scratch+8,8⟩], traceMark base 0x3cc 3,
   traceMark base 0x3cf 4, traceMark base 0x3d3 6]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
/-- The encoder loads its measured root length and tests the native carry
for adding the output ABI header. No output bytes are touched. -/
theorem encode_root_size_carry
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick root : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x3c8) (live : state.ms = none)
    (image : ImageLoaded base state.mem) (rootWord : WordAt state.mem.read (state.regs.get .rbp) 8 root)
    (safe : canonical (base + 0x55e) = true)
    (fetch : ∀ row ∈ [(0x3c8, 4), (0x3cc, 3), (0x3cf, 4), (0x3d3, 6)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rbp + 8, 8⟩ = true)
    (continues : ∀ next, next.rip = (if wordLimit ≤ root + 24 then base + 0x55e else base + 0x3d9) →
      next.ms = none → next.mem = state.mem →
      next.regs.get .r9 = BitVec.ofNat 64 root →
      (∀ r, r ≠ .r9 → r ≠ .r10 → next.regs.get r = state.regs.get r) →
      next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 4) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 4 ∧
      head = (encodeCarryShape base (state.regs.get .rbp)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 4) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let loaded := linkedWordLoad base 0x3cc .r9 (state.regs.get .rbp + 8) state
  let moved := linkedRegMove base 0x3cf .r10 .r9 loaded
  let added := immediateState base 0x3d3 .add .r10 24 moved
  let taken := decide (wordLimit ≤ root + 24)
  let next := linkedBranchResult base 0x3d9 0x55e taken added
  have rootValue : state.mem.readSize .q (state.regs.get .rbp + 8#64) = BitVec.ofNat 64 root :=
    read_word_at rootWord
  have sumInput : moved.regs.get .r10 = BitVec.ofNat 64 root := by
    simp [moved, loaded, linkedRegMove, linkedWordLoad, Regs.get_set_same, rootValue]
  have carry : Cc.b.eval added.flags = taken := by
    simp [added, immediateState, ImmediateOp.flags, Cc.eval, Flags.add, Flags.addCF, Value.uval, taken,
      sumInput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show root < 2^64 from rootWord.1), wordLimit]
  have branch : next.rip = (if wordLimit ≤ root + 24 then base + 0x55e else base + 0x3d9) := by
    simp [next, linkedBranchResult, taken]
    split <;> rfl
  have first := linked_load_word
    (show imageDecode 0x3c8 = some (.move .q (.reg .r9) (.mem rootSlot), 4) by decide +kernel)
    pc image live rfl (by simp [rootSlot, Ea.addr, Ea.offset, Cpu.getReg]) (pc.symm ▸ fetch (0x3c8, 4) (by simp)) read
  have second := linked_move_reg
    (show imageDecode 0x3cc = some (.move .q (.reg .r10) (.reg .r9), 3) by decide +kernel)
    (state := loaded) rfl image live (fetch (0x3cc, 3) (by simp))
  have third := linked_imm (op := .add)
    (show imageDecode 0x3cf = some (.binary .add .q (.reg .r10) (.imm 24), 4) by decide +kernel)
    (state := moved) rfl image live (fetch (0x3cf, 4) (by simp))
  have fourth := linked_branch
    (show imageDecode 0x3d3 = some (.branch .b 0x185, 6) by decide +kernel)
    (state := added) rfl image live carry (yes := 0x55e) (by decide +kernel)
    (fun _ => safe) (fetch (0x3d3, 6) (by simp))
  obtain ⟨out, tail, run, fields⟩ := continues next branch live rfl
    (by simp [next, linkedBranchResult, added, immediateState, ImmediateOp.regs, moved, linkedRegMove,
      loaded, linkedWordLoad, Regs.get_set_ne, Regs.get_set_same, rootValue])
    (by
      intro r nine ten
      simp [next, linkedBranchResult, added, immediateState, ImmediateOp.regs, moved, linkedRegMove,
        loaded, linkedWordLoad, Regs.get_set_ne, nine.symm, ten.symm])
    (by rfl)
  exact ⟨out, [observation (.move .q (.reg .r9) (.mem rootSlot)) 4 state,
      observation (.move .q (.reg .r10) (.reg .r9)) 3 loaded,
      observation (.binary .add .q (.reg .r10) (.imm 24)) 4 moved,
      observation (.branch .b 0x185) 6 added], tail, rfl,
    by simp [encodeCarryShape, traceMark, stackEvent, observation, pc, loaded, moved, added, linkedWordLoad,
      linkedRegMove, immediateState, ImmediateOp.regs, Regs.get_set_ne, rootSlot, Ea.addr, Ea.offset, Size.bytes],
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide))
        (runUntilReturn_prepend third (.inl (by decide))
          (runUntilReturn_prepend fourth (.inl (by decide)) run))), fields⟩

end Rlp.X86_64
