import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeCopyBytes

namespace Rlp.X86_64

open X86 Crypto.Baseline

private def copyInput : Ea := { base := some .rsi }
private def copyOutput : Ea := { base := some .r14 }
private def backToWords : Val := BitVec.ofInt 64 (-0x1a)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1700000 in
/-- One actual eight-byte iteration of the x86 encoder's native copy loop. -/
theorem encode_copy_word_chunk
    {code : Region} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x4a7) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (codeValid : code.Valid) (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (enough : 8 ≤ (state.regs.get .r9).toNat)
    (jumpSafe : canonical (code.base + 0x4a7) = true)
    (fetch : ∀ row ∈ [(0x4a7, 4), (0x4ab, 2), (0x4ad, 3), (0x4b0, 3), (0x4b3, 4),
      (0x4b7, 4), (0x4bb, 4), (0x4bf, 2)],
      allowed ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rsi, 8⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 8⟩ = true)
    (disjoint : ∀ lane < 8, ¬ code.Contains (state.regs.get .r14 + BitVec.ofNat 64 lane))
    (continues : ∀ next : Cpu, next.rip = code.base + 0x4a7 → next.ms = none →
      next.regs.get .rsi = state.regs.get .rsi + 8 →
      next.regs.get .r14 = state.regs.get .r14 + 8 →
      next.regs.get .r9 = state.regs.get .r9 - 8 →
      (∀ r, r ≠ .rsi → r ≠ .r14 → r ≠ .r9 → r ≠ .rax → next.regs.get r = state.regs.get r) →
      next.mem = state.mem.writeSize .q (state.regs.get .r14) (state.mem.readSize .q (state.regs.get .rsi)) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 8) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 8 ∧
      head = (wordCopyShape code.base (state.regs.get .rsi) (state.regs.get .r14)).map (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base allowed sequential (fuel + 8) 0
      tick state = some (out, head ++ tail) ∧ post out tail := by
  let tested := immediateState code.base 0x4ab .cmp .r9 8 state
  let source := linkedBranchResult code.base 0x4ad 0x4c1 false tested
  let loaded := linkedWordLoad code.base 0x4b0 .rax (state.regs.get .rsi) source
  let stored := linkedRegStore code.base 0x4b3 .q .rax (state.regs.get .r14) loaded
  let advancedSource := immediateState code.base 0x4b7 .add .rsi 8 stored
  let advancedDest := immediateState code.base 0x4bb .add .r14 8 advancedSource
  let deducted := immediateState code.base 0x4bf .sub .r9 8 advancedDest
  let next := {deducted with rip := code.base + 0x4a7}
  have testedBelow : Cc.b.eval tested.flags = false := by
    rw [immediate_cmp_b, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr enough
  have loadAddr : ∀ ip, copyInput.addr source ip = state.regs.get .rsi := by
    intro ip
    simp [copyInput, Ea.addr, Ea.offset, Cpu.getReg, source, linkedBranchResult,
      tested, immediateState, ImmediateOp.regs]
  have storeAddr : ∀ ip, copyOutput.addr loaded ip = state.regs.get .r14 := by
    intro ip
    simp [copyOutput, Ea.addr, Ea.offset, Cpu.getReg, loaded, linkedWordLoad, source, linkedBranchResult,
      tested, immediateState, ImmediateOp.regs, Regs.get_set_ne]
  have setWord : stored.mem =
      state.mem.writeSize .q (state.regs.get .r14) (state.mem.readSize .q (state.regs.get .rsi)) := by
    simp [stored, linkedRegStore, loaded, linkedWordLoad, source, linkedBranchResult, tested,
      immediateState, Cpu.getReg, Regs.get_set_same]
  have codeAfter : ImageLoaded code.base stored.mem := by
    rw [setWord]
    exact imagePreserved_word_store codeValid codeFits image disjoint
  have cmp := linked_imm (op := .cmp)
    (show imageDecode 0x4a7 = some (.binary .cmp .q (.reg .r9) (.imm 8), 4) by decide +kernel)
    pc image live (pc.symm ▸ fetch (0x4a7, 4) (by simp))
  have pass := linked_branch
    (show imageDecode 0x4ab = some (.branch .b 0x14, 2) by decide +kernel)
    (state := tested) rfl image live testedBelow
    (yes := 0x4c1) (by decide +kernel) (by intro wrong; cases wrong) (fetch (0x4ab, 2) (by simp))
  have load := linked_load_word
    (show imageDecode 0x4ad = some (.move .q (.reg .rax) (.mem copyInput), 3) by decide +kernel)
    (state := source) rfl image live rfl (loadAddr _) (fetch (0x4ad, 3) (by simp)) read
  have store := linked_store_reg
    (show imageDecode 0x4b0 = some (.move .q (.mem copyOutput) (.reg .rax), 3) by decide +kernel)
    (state := loaded) rfl image live rfl (storeAddr _) (fetch (0x4b0, 3) (by simp)) write
  have sourceNext := linked_imm (op := .add)
    (show imageDecode 0x4b3 = some (.binary .add .q (.reg .rsi) (.imm 8), 4) by decide +kernel)
    (state := stored) rfl codeAfter live (fetch (0x4b3, 4) (by simp))
  have destNext := linked_imm (op := .add)
    (show imageDecode 0x4b7 = some (.binary .add .q (.reg .r14) (.imm 8), 4) by decide +kernel)
    (state := advancedSource) rfl codeAfter live (fetch (0x4b7, 4) (by simp))
  have countNext := linked_imm (op := .sub)
    (show imageDecode 0x4bb = some (.binary .sub .q (.reg .r9) (.imm 8), 4) by decide +kernel)
    (state := advancedDest) rfl codeAfter live (fetch (0x4bb, 4) (by simp))
  have back := linked_jump
    (show imageDecode 0x4bf = some (.jump backToWords, 2) by decide +kernel)
    (state := deducted) rfl codeAfter live (yes := 0x4a7) (by decide +kernel) jumpSafe (fetch (0x4bf, 2) (by simp))
  obtain ⟨out, tail, run, result⟩ := continues next rfl live
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, immediateState,
      ImmediateOp.regs, linkedRegStore, linkedWordLoad, linkedBranchResult, Regs.get_set_ne, Regs.get_set_same])
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, immediateState,
      ImmediateOp.regs, linkedRegStore, linkedWordLoad, linkedBranchResult, Regs.get_set_ne, Regs.get_set_same])
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, immediateState,
      ImmediateOp.regs, linkedRegStore, linkedWordLoad, linkedBranchResult, Regs.get_set_ne, Regs.get_set_same])
    (by
      intro r si dest count accum
      simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, immediateState,
        ImmediateOp.regs, linkedRegStore, linkedWordLoad, linkedBranchResult, Regs.get_set_ne,
        Ne.symm si, Ne.symm dest, Ne.symm count, Ne.symm accum])
    setWord
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, immediateState,
      ImmediateOp.flags, linkedRegStore, linkedWordLoad, linkedBranchResult, Flags.add, Flags.sub, Flags.fromResult])
    codeAfter
  refine ⟨out, [observation (.binary .cmp .q (.reg .r9) (.imm 8)) 4 state,
    observation (.branch .b 0x14) 2 tested,
    observation (.move .q (.reg .rax) (.mem copyInput)) 3 source,
    observation (.move .q (.mem copyOutput) (.reg .rax)) 3 loaded,
    observation (.binary .add .q (.reg .rsi) (.imm 8)) 4 stored,
    observation (.binary .add .q (.reg .r14) (.imm 8)) 4 advancedSource,
    observation (.binary .sub .q (.reg .r9) (.imm 8)) 4 advancedDest,
    observation (.jump backToWords) 2 deducted], tail, rfl, ?_, ?_, result⟩
  · simp only [wordCopyShape, wordCopyGate, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.cons.injEq, observation, traceMark, stackEvent, measure_move_load, copy_store_accesses,
      measure_binary_imm, measure_branch_accesses, measure_jump_accesses,
      loadAddr, storeAddr, ImmediateOp.regs]
    simp [pc, tested, source, loaded, stored, advancedSource, advancedDest, deducted, immediateState,
      ImmediateOp.regs, linkedBranchResult, linkedWordLoad, linkedRegStore, Regs.get_set_ne, Size.bytes]
  · exact runUntilReturn_prepend cmp (.inl (by decide))
      (runUntilReturn_prepend pass (.inl (by decide))
        (runUntilReturn_prepend load (.inl (by decide))
          (runUntilReturn_prepend store (.inl (by decide))
            (runUntilReturn_prepend sourceNext (.inl (by decide))
              (runUntilReturn_prepend destNext (.inl (by decide))
                (runUntilReturn_prepend countNext (.inl (by decide))
                  (runUntilReturn_prepend back (.inl (by decide)) run)))))))

end Rlp.X86_64
