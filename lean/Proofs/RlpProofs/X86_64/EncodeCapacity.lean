import RlpProofs.X86_64.EncodeSizingCarry

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private def capacitySlot : Ea := { base := some .r13 }

def encodeCapacityShape (base output : Val) (capacity : Nat) : List Event :=
  [traceMark base 0x3d9 4 [⟨.read,output,8⟩], traceMark base 0x3dd 4, traceMark base 0x3e1 6] ++
    if capacity < 24 then [] else [traceMark base 0x3e7 3, traceMark base 0x3ea 6]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
/-- Native sizing checks subtract 24 first, then compare the available bytes
to the measured payload. Capacity refusal never touches the output. -/
theorem encode_capacity_guard
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick capacity root : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x3d9) (live : state.ms = none)
    (image : ImageLoaded base state.mem)
    (capacityWord : WordAt state.mem.read (state.regs.get .r13) 0 capacity)
    (rootReg : state.regs.get .r9 = BitVec.ofNat 64 root) (rootFits : root < wordLimit)
    (safe : canonical (base + 0x557) = true)
    (fetch : ∀ row ∈ [(0x3d9, 4), (0x3dd, 4), (0x3e1, 6), (0x3e7, 3), (0x3ea, 6)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .r13, 8⟩ = true)
    (continues : ∀ next (instructions : Nat), instructions ≤ 5 →
      next.rip = (if capacity < root + 24 then base + 0x557 else base + 0x3f0) →
      next.ms = none → next.mem = state.mem →
      (∀ r, r ≠ .r10 → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + instructions) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length ≤ 5 ∧
      head = (encodeCapacityShape base (state.regs.get .r13) capacity).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 5) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let loaded := linkedWordLoad base 0x3dd .r10 (state.regs.get .r13) state
  let subtracted := immediateState base 0x3e1 .sub .r10 24 loaded
  have sizeWord : state.mem.readSize .q (state.regs.get .r13) = BitVec.ofNat 64 capacity := by
    have word := read_word_at capacityWord
    change state.mem.readSize .q (state.regs.get .r13 + 0#64) = _ at word
    rwa [BitVec.add_zero] at word
  have startValue : loaded.regs.get .r10 = BitVec.ofNat 64 capacity := by
    simp [loaded, linkedWordLoad, Regs.get_set_same, sizeWord]
  have limit : capacity < 2 ^ 64 := capacityWord.1
  have step0 := linked_load_word
    (show imageDecode 0x3d9 = some (.move .q (.reg .r10) (.mem capacitySlot), 4) by decide +kernel)
    pc image live rfl (by simp [capacitySlot, Ea.addr, Ea.offset, Cpu.getReg])
    (pc.symm ▸ fetch (0x3d9, 4) (by simp)) read
  have step1 := linked_imm (op := .sub)
    (show imageDecode 0x3dd = some (.binary .sub .q (.reg .r10) (.imm 24), 4) by decide +kernel)
    (state := loaded) rfl image live (fetch (0x3dd, 4) (by simp))
  have underflow : Cc.b.eval subtracted.flags = decide (capacity < 24) := by
    rw [immediate_sub_b, startValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
    rfl
  have keep (r : GPR) (different : r ≠ .r10) : subtracted.regs.get r = state.regs.get r := by
    simp [subtracted, immediateState, ImmediateOp.regs, loaded, linkedWordLoad,
      Regs.get_set_ne, different.symm]
  by_cases short : capacity < 24
  · let next := linkedBranchResult base 0x3e7 0x557 true subtracted
    have carry : Cc.b.eval subtracted.flags = true := underflow.trans (decide_eq_true short)
    have step2 := linked_branch
      (show imageDecode 0x3e1 = some (.branch .b 0x170, 6) by decide +kernel)
      (state := subtracted) rfl image live carry (yes := 0x557) (by decide +kernel)
      (fun _ => safe) (fetch (0x3e1, 6) (by simp))
    have stop : next.rip = (if capacity < root + 24 then base + 0x557 else base + 0x3f0) := by
      rw [if_pos (by omega)]
      rfl
    obtain ⟨out, tail, run, fields⟩ := continues next 3 (by decide) stop live rfl keep rfl
    have complete := runUntilReturn_prepend step0 (.inl (by decide))
      (runUntilReturn_prepend step1 (.inl (by decide))
        (runUntilReturn_prepend step2 (.inl (by decide)) run))
    exact ⟨out, [observation (.move .q (.reg .r10) (.mem capacitySlot)) 4 state,
        observation (.binary .sub .q (.reg .r10) (.imm 24)) 4 loaded,
        observation (.branch .b 0x170) 6 subtracted], tail, by simp only [List.length_cons, List.length_nil]; decide,
      by simp [encodeCapacityShape, traceMark, stackEvent, observation, pc, short, capacitySlot, Ea.addr, Ea.offset,
        loaded, subtracted, linkedWordLoad, immediateState, ImmediateOp.regs, Regs.get_set_ne, Size.bytes],
      runUntilReturn_moreFuel _ _ _ complete 2, fields⟩
  · let checked := linkedBranchResult base 0x3e7 0x557 false subtracted
    let compared := cmpRegs base 0x3ea .r10 .r9 checked
    let guard := decide (capacity < root + 24)
    let next := linkedBranchResult base 0x3f0 0x557 guard compared
    have carry : Cc.b.eval subtracted.flags = false := underflow.trans (decide_eq_false short)
    have step2 := linked_branch
      (show imageDecode 0x3e1 = some (.branch .b 0x170, 6) by decide +kernel)
      (state := subtracted) rfl image live carry (yes := 0x557) (by decide +kernel)
      (fun _ => safe) (fetch (0x3e1, 6) (by simp))
    have step3 := linked_cmp_regs
      (show imageDecode 0x3e7 = some (.binary .cmp .q (.reg .r10) (.reg .r9), 3) by decide +kernel)
      (state := checked) rfl image live (fetch (0x3e7, 3) (by simp))
    have remaining : (checked.regs.get .r10).toNat = capacity - 24 := by
      change ((loaded.regs.set .r10 (loaded.regs.get .r10 - 24)).get .r10).toNat = _
      rw [Regs.get_set_same, startValue]
      have outsideSub : (24 : Val) ≤ BitVec.ofNat 64 capacity := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
        exact Nat.le_of_not_gt short
      rw [BitVec.toNat_sub_of_le outsideSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
      rfl
    have measuredRoot : checked.regs.get .r9 = BitVec.ofNat 64 root := (keep .r9 (by decide)).trans rootReg
    have take : Cc.b.eval compared.flags = guard := by
      rw [cmp_regs_b, remaining, measuredRoot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2 ^ 64 from rootFits)]
      have same : (capacity - 24 < root) ↔ capacity < root + 24 := by omega
      simp only [guard, same]
    have step4 := linked_branch
      (show imageDecode 0x3ea = some (.branch .b 0x167, 6) by decide +kernel)
      (state := compared) rfl image live take (yes := 0x557) (by decide +kernel)
      (fun _ => safe) (fetch (0x3ea, 6) (by simp))
    have stop : next.rip = (if capacity < root + 24 then base + 0x557 else base + 0x3f0) := by
      simp [next, linkedBranchResult, guard]
      split <;> rfl
    obtain ⟨out, tail, run, fields⟩ := continues next 5 (by decide) stop live rfl keep rfl
    exact ⟨out, [observation (.move .q (.reg .r10) (.mem capacitySlot)) 4 state,
        observation (.binary .sub .q (.reg .r10) (.imm 24)) 4 loaded,
        observation (.branch .b 0x170) 6 subtracted,
        observation (.binary .cmp .q (.reg .r10) (.reg .r9)) 3 checked,
        observation (.branch .b 0x167) 6 compared], tail, by simp only [List.length_cons, List.length_nil]; decide,
      by simp [encodeCapacityShape, traceMark, stackEvent, observation, pc, short, capacitySlot, Ea.addr, Ea.offset,
        loaded, subtracted, checked, compared, linkedBranchResult, cmpRegs, linkedWordLoad, immediateState,
        ImmediateOp.regs, Regs.get_set_ne, Size.bytes],
      runUntilReturn_prepend step0 (.inl (by decide))
        (runUntilReturn_prepend step1 (.inl (by decide))
          (runUntilReturn_prepend step2 (.inl (by decide))
            (runUntilReturn_prepend step3 (.inl (by decide))
              (runUntilReturn_prepend step4 (.inl (by decide)) run)))), fields⟩

end Rlp.X86_64
