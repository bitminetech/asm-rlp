import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

def recordGuardShape (base : Val) : List Event := [traceMark base 0x41b 3, traceMark base 0x41e 6]
def recordSelectShape (base row : Val) : List Event :=
  [traceMark base 0x424 3, traceMark base 0x427 4, traceMark base 0x42b 3,
   traceMark base 0x42e 4 [⟨.read, row, 8⟩], traceMark base 0x432 6]

set_option maxRecDepth 12000 in
/-- The encoder's native loop compares the forward cursor against the record
count using an unsigned branch before accessing the table. -/
theorem encode_record_guard
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick i count : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x41b) (live : state.ms = none)
    (image : ImageLoaded base state.mem)
    (index : state.regs.get .r15 = BitVec.ofNat 64 i) (indexFit : i < wordLimit)
    (counting : state.regs.get .r13 = BitVec.ofNat 64 count) (countFit : count < wordLimit)
    (safe : canonical (base + 0x553) = true)
    (f0 : allowed ⟨.fetch, base + 0x41b, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x41e, 6⟩ = true)
    (continues : ∀ next, next.rip = (if count ≤ i then base + 0x553 else base + 0x424) →
      next.ms = none → next.mem = state.mem → next.regs = state.regs → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧ head = (recordGuardShape base).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let checked := cmpRegs base 0x41e .r15 .r13 state
  let stop := decide (count ≤ i)
  let next := linkedBranchResult base 0x424 0x553 stop checked
  have check : Cc.ae.eval checked.flags = stop := by
    change (! (Cc.b.eval checked.flags)) = stop
    rw [cmp_regs_b, index, counting, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2^64 from indexFit), Nat.mod_eq_of_lt (show count < 2^64 from countFit)]
    by_cases le : count ≤ i
    · simp [stop, le, Nat.not_lt.mpr le]
    · simp [stop, le, Nat.lt_of_not_ge le]
  have dest : next.rip = (if count ≤ i then base + 0x553 else base + 0x424) := by
    simp [next, linkedBranchResult, stop]
    split <;> rfl
  have first := linked_cmp_regs
    (show imageDecode 0x41b = some (.binary .cmp .q (.reg .r15) (.reg .r13), 3) by decide +kernel)
    pc image live (pc.symm ▸ f0)
  have second := linked_branch
    (show imageDecode 0x41e = some (.branch .ae 0x12f, 6) by decide +kernel)
    (state := checked) rfl image live check (yes := 0x553) (by decide +kernel) (fun _ => safe) f1
  obtain ⟨out, tail, run, fields⟩ := continues next dest live rfl rfl rfl
  exact ⟨out, [observation (.binary .cmp .q (.reg .r15) (.reg .r13)) 3 state,
      observation (.branch .ae 0x12f) 6 checked], tail, rfl,
    by simp [recordGuardShape, traceMark, stackEvent, observation, pc, checked, cmpRegs],
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run), fields⟩

private def kindSlot : Ea := { base := some .r10 }

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1300000 in
/-- The linked instructions compute the native record pointer and load the
kind discriminator before dispatching to the byte or list writer. -/
theorem encode_record_select
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick i : Nat} {record : Record}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x424) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (index : state.regs.get .r15 = BitVec.ofNat 64 i)
    (kind : WordAt state.mem.read (state.regs.get .r12) (32 * i) (if record.kind = .bytes then 1 else 2))
    (safe : canonical (base + 0x4db) = true)
    (fetch : ∀ row ∈ [(0x424, 3), (0x427, 4), (0x42b, 3), (0x42e, 4), (0x432, 6)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .r12 + BitVec.ofNat 64 (32 * i), 8⟩ = true)
    (continues : ∀ next, next.rip = (if record.kind = .bytes then base + 0x438 else base + 0x4db) →
      next.ms = none → next.mem = state.mem →
      next.regs.get .r10 = state.regs.get .r12 + BitVec.ofNat 64 (32 * i) →
      (∀ r, r ≠ .r10 → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 5) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 5 ∧
      head = (recordSelectShape base (state.regs.get .r12 + BitVec.ofNat 64 (32*i))).map
        (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn base allowed sequential (fuel + 5) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let addr := state.regs.get .r12 + BitVec.ofNat 64 (32 * i)
  let moved := linkedRegMove base 0x427 .r10 .r15 state
  let shifted := shiftedReg base 0x42b .shl .r10 5 moved
  let added := addedReg base 0x42e .r10 .r12 shifted
  let tested := comparedWord base 0x432 addr 1 added
  let list := decide (record.kind ≠ .bytes)
  let next := linkedBranchResult base 0x438 0x4db list tested
  have ptr : added.regs.get .r10 = addr := by
    have mul : BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      change ((i % 2^64) * 32) % 2^64 = (32 * i) % 2^64
      simp [Nat.mul_comm]
    simp [added, addedReg, shifted, shiftedReg, moved, linkedRegMove, index, Regs.get_set_ne,
      Regs.get_set_same, addr, mul, BitVec.add_comm]
  have address : ∀ next, kindSlot.addr added next = addr := by
    intro ip
    simpa [kindSlot, Ea.addr, Ea.offset] using ptr
  have verdict : Cc.ne.eval tested.flags = list := by
    have value := read_word_at kind
    change Cc.ne.eval (Flags.sub .q (state.mem.readSize .q addr) 1 added.flags) = list
    rw [flags_cmp_ne, value]
    by_cases bytes : record.kind = .bytes <;> simp [list, bytes] <;> decide +kernel
  have endpoint : next.rip = (if record.kind = .bytes then base + 0x438 else base + 0x4db) := by
    simp [next, linkedBranchResult, list]
    split <;> rfl
  have a := linked_move_reg
    (show imageDecode 0x424 = some (.move .q (.reg .r10) (.reg .r15), 3) by decide +kernel)
    pc image live (pc.symm ▸ fetch (0x424, 3) (by simp))
  have b := linked_shift_imm
    (show imageDecode 0x427 = some (.shift .shl .q (.reg .r10) (.imm8 5), 4) by decide +kernel)
    (state := moved) rfl image live (by decide +kernel) (fetch (0x427, 4) (by simp))
  have c := linked_add_regs
    (show imageDecode 0x42b = some (.binary .add .q (.reg .r10) (.reg .r12), 3) by decide +kernel)
    (state := shifted) rfl image live (fetch (0x42b, 3) (by simp))
  have d := linked_cmp_word
    (show imageDecode 0x42e = some (.binary .cmp .q (.mem kindSlot) (.imm 1), 4) by decide +kernel)
    (state := added) rfl image live rfl (address _) (fetch (0x42e, 4) (by simp)) read
  have e := linked_branch
    (show imageDecode 0x432 = some (.branch .ne 0xa3, 6) by decide +kernel)
    (state := tested) rfl image live verdict (yes := 0x4db) (by decide +kernel)
    (fun _ => safe) (fetch (0x432, 6) (by simp))
  obtain ⟨out, tail, run, fields⟩ := continues next endpoint live rfl ptr
    (by
      intro r fixed
      simp [next, linkedBranchResult, tested, comparedWord, added, addedReg, shifted, shiftedReg, moved,
        linkedRegMove, Regs.get_set_ne, fixed.symm])
    (by
      simp [next, linkedBranchResult, tested, comparedWord, added, addedReg, shifted, shiftedReg, moved,
        linkedRegMove, Flags.sub, Flags.add, Flags.fromResult]
      unfold Flags.shiftFlags
      rfl)
  exact ⟨out, [observation (.move .q (.reg .r10) (.reg .r15)) 3 state,
      observation (.shift .shl .q (.reg .r10) (.imm8 5)) 4 moved,
      observation (.binary .add .q (.reg .r10) (.reg .r12)) 3 shifted,
      observation (.binary .cmp .q (.mem kindSlot) (.imm 1)) 4 added,
      observation (.branch .ne 0xa3) 6 tested], tail, rfl,
    by
      simp only [recordSelectShape, traceMark, stackEvent, observation, measure_compare_mem_imm, address]
      simp [stackEvent, pc, moved, shifted, added, tested, linkedRegMove, shiftedReg, addedReg, comparedWord,
        Regs.get_set_ne, addr, Size.bytes],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide))
          (runUntilReturn_prepend d (.inl (by decide))
            (runUntilReturn_prepend e (.inl (by decide)) run)))), fields⟩

end Rlp.X86_64
