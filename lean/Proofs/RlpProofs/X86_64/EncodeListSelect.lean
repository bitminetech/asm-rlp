import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private def measuredSlot : Ea := { base := some .rbp, index := some .r15, scale := .s8 }

def listSelectShape (base slot : Val) : List Event :=
  [traceMark base 0x4db 5 [⟨.read,slot,8⟩], traceMark base 0x4e0 4, traceMark base 0x4e4 2]

set_option maxRecDepth 12000 in
/-- Choose the actual short or long list prefix from the measured total.
The load indexes the already initialized scratch table. -/
theorem encode_list_select
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick index length : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x4db) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (counter : state.regs.get .r15 = BitVec.ofNat 64 index)
    (word : WordAt state.mem.read (state.regs.get .rbp) (8 * index) length)
    (safe : canonical (base + 0x4f5) = true)
    (f0 : allowed ⟨.fetch, base + 0x4db, 5⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x4e0, 4⟩ = true)
    (f2 : allowed ⟨.fetch, base + 0x4e4, 2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rbp + BitVec.ofNat 64 (8 * index), 8⟩ = true)
    (continues : ∀ next, next.rip = (if 56 < length then base + 0x4f5 else base + 0x4e6) →
      next.ms = none → next.mem = state.mem → next.regs.get .r9 = BitVec.ofNat 64 length →
      (∀ r, r ≠ .r9 → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 3) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 3 ∧
      head = (listSelectShape base (state.regs.get .rbp + BitVec.ofNat 64 (8*index))).map
        (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn base allowed sequential (fuel + 3) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let slot := state.regs.get .rbp + BitVec.ofNat 64 (8 * index)
  let loaded := linkedWordLoad base 0x4e0 .r9 slot state
  let checked := immediateState base 0x4e4 .cmp .r9 56 loaded
  let take := decide (56 < length)
  let next := linkedBranchResult base 0x4e6 0x4f5 take checked
  have address : ∀ next, measuredSlot.addr state next = slot := by
    intro ip
    simp [slot, measuredSlot, Ea.addr, Ea.offset, Scale.toVal, counter, BitVec.ofNat_mul, BitVec.mul_comm]
  have value : loaded.regs.get .r9 = BitVec.ofNat 64 length := by
    simpa [loaded, linkedWordLoad, Regs.get_set_same, slot] using read_word_at word
  have fits : length < 2^64 := word.1
  have below : Cc.b.eval checked.flags = decide (length < 56) := by
    rw [immediate_cmp_b, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    rfl
  have equal : Cc.e.eval checked.flags = decide (length = 56) := by
    change Cc.e.eval (Flags.sub .q (loaded.regs.get .r9) 56 loaded.flags) = _
    rw [flags_cmp_eq, value]
    have same : (BitVec.ofNat 64 length = 56#64) ↔ length = 56 := by
      constructor
      · intro eq
        have n := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at n
        exact n
      · rintro rfl
        rfl
    simp [same]
  have decision : Cc.a.eval checked.flags = take := by
    change (!Cc.b.eval checked.flags && !Cc.e.eval checked.flags) = _
    rw [below, equal]
    by_cases high : 56 < length
    · simp [take, high, Nat.not_lt.mpr (Nat.le_of_lt high), Ne.symm (Nat.ne_of_lt high)]
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt high) with low | same
      · simp [take, high, low]
      · simp [take, high, same]
  have endpoint : next.rip = (if 56 < length then base + 0x4f5 else base + 0x4e6) := by
    simp [next, linkedBranchResult, take]
    split <;> rfl
  have a := linked_load_word
    (show imageDecode 0x4db = some (.move .q (.reg .r9) (.mem measuredSlot), 5) by decide +kernel)
    pc image live rfl (address _) (pc.symm ▸ f0) read
  have b := linked_imm (op := .cmp)
    (show imageDecode 0x4e0 = some (.binary .cmp .q (.reg .r9) (.imm 56), 4) by decide +kernel)
    (state := loaded) rfl image live f1
  have c := linked_branch (show imageDecode 0x4e4 = some (.branch .a 0xf, 2) by decide +kernel)
    (state := checked) rfl image live decision (yes := 0x4f5) (by decide +kernel) (fun _ => safe) f2
  obtain ⟨out, tail, run, fields⟩ := continues next endpoint live rfl value
    (by intro r other; simp [next, linkedBranchResult, checked, immediateState, ImmediateOp.regs,
      loaded, linkedWordLoad, Regs.get_set_ne, other.symm]) rfl
  exact ⟨out, [observation (.move .q (.reg .r9) (.mem measuredSlot)) 5 state,
    observation (.binary .cmp .q (.reg .r9) (.imm 56)) 4 loaded,
    observation (.branch .a 0xf) 2 checked], tail, rfl,
    by
      simp only [listSelectShape, traceMark, observation, measure_move_load, address]
      simp [stackEvent, pc, loaded, checked, linkedWordLoad, immediateState, ImmediateOp.regs,
        Regs.get_set_ne, slot, Size.bytes],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide)) run)), fields⟩

end Rlp.X86_64
