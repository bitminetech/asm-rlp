import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeCopyBytes

namespace Rlp.X86_64

open X86 Crypto.Baseline

private def copyInput : Ea := { base := some .rsi }
private def copyOutput : Ea := { base := some .r14 }
private def backToBytes : Val := BitVec.ofInt 64 (-0x1a)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1700000 in
/-- One native trailing-byte iteration, with its exact one-byte load/store
and the updated source, destination, and remaining length. -/
theorem encode_copy_tail_chunk
    {code : Region} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x4c1) (live : state.ms = none)
    (loadedImage : ImageLoaded code.base state.mem)
    (codeValid : code.Valid) (codeFits : image.size ≤ code.bytes)
    (nonzero : state.regs.get .r9 ≠ 0) (jumpSafe : canonical (code.base + 0x4c1) = true)
    (fetch : ∀ row ∈ [(0x4c1, 3), (0x4c4, 6), (0x4ca, 3), (0x4cd, 3), (0x4d0, 3),
      (0x4d3, 3), (0x4d6, 3), (0x4d9, 2)],
      allowed ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rsi, 1⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 1⟩ = true)
    (disjoint : ∀ lane < 1, ¬ code.Contains (state.regs.get .r14 + BitVec.ofNat 64 lane))
    (continues : ∀ next : Cpu, next.rip = code.base + 0x4c1 → next.ms = none →
      next.regs.get .rsi = state.regs.get .rsi + 1 →
      next.regs.get .r14 = state.regs.get .r14 + 1 →
      next.regs.get .r9 = state.regs.get .r9 - 1 →
      (∀ r, r ≠ .rsi → r ≠ .r14 → r ≠ .r9 → r ≠ .rax → next.regs.get r = state.regs.get r) →
      next.mem = state.mem.write (state.regs.get .r14) (state.mem.read (state.regs.get .rsi)) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 8) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 8 ∧
      head = (byteCopyShape code.base (state.regs.get .rsi) (state.regs.get .r14)).map (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base allowed sequential (fuel + 8) 0
      tick state = some (out, head ++ tail) ∧ post out tail := by
  let tested := testedReg code.base 0x4c4 .r9 state
  let source := linkedBranchResult code.base 0x4ca 0x54b false tested
  let loaded := linkedByteLoad code.base 0x4cd .rax (state.regs.get .rsi) source
  let stored := linkedRegStore code.base 0x4d0 .b .rax (state.regs.get .r14) loaded
  let advancedSource := countState code.base 0x4d3 true .rsi stored
  let advancedDest := countState code.base 0x4d6 true .r14 advancedSource
  let deducted := countState code.base 0x4d9 false .r9 advancedDest
  let next := {deducted with rip := code.base + 0x4c1}
  have testedNonzero : Cc.e.eval tested.flags = false := by
    rw [tested_reg_eq, decide_eq_false_iff_not]
    exact nonzero
  have loadAddr : ∀ ip, copyInput.addr source ip = state.regs.get .rsi := by
    intro ip
    simp [copyInput, Ea.addr, Ea.offset, Cpu.getReg, source, linkedBranchResult, tested, testedReg]
  have storeAddr : ∀ ip, copyOutput.addr loaded ip = state.regs.get .r14 := by
    intro ip
    simp [copyOutput, Ea.addr, Ea.offset, Cpu.getReg, loaded, linkedByteLoad, source, linkedBranchResult,
      tested, testedReg, Regs.get_set_ne]
  have setByte : stored.mem =
      state.mem.write (state.regs.get .r14) (state.mem.read (state.regs.get .rsi)) := by
    simp [stored, linkedRegStore, loaded, linkedByteLoad, source, linkedBranchResult, tested, testedReg,
      Cpu.getReg, Regs.get_set_same, Mem.writeSize, Mem.writeN, Value.trunc,
      show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide +kernel]
    rw [show (255#8 : BitVec 8) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]
  have codeAfter : ImageLoaded code.base stored.mem := by
    intro site member
    rw [← loadedImage site member]
    obtain ⟨routine, _, belongs⟩ := List.mem_flatMap.mp member
    have bound := (site_checked belongs).1
    unfold Site.next at bound
    apply Array.ext
    · simp [readBytes]
    · intro i h other
      simp only [readBytes, Array.getElem_ofFn, setByte]
      apply congrArg UInt8.ofBitVec
      apply Mem.read_write_ne
      intro eq
      have away := disjoint 0 (by decide)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at away
      apply away
      rw [← eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply code_address codeValid
      have inside : i < site.length := by simpa [readBytes] using h
      omega
  have test := linked_test_reg
    (show imageDecode 0x4c1 = some (.binary .test .q (.reg .r9) (.reg .r9), 3) by decide +kernel)
    pc loadedImage live (pc.symm ▸ fetch (0x4c1, 3) (by simp))
  have pass := linked_branch
    (show imageDecode 0x4c4 = some (.branch .e 0x81, 6) by decide +kernel)
    (state := tested) rfl loadedImage live testedNonzero
    (yes := 0x54b) (by decide +kernel) (by intro wrong; cases wrong) (fetch (0x4c4, 6) (by simp))
  have load := linked_load_byte
    (show imageDecode 0x4ca = some (.zeroByte .d .rax (.mem copyInput), 3) by decide +kernel)
    (state := source) rfl loadedImage live rfl (loadAddr _) (fetch (0x4ca, 3) (by simp)) read
  have store := linked_store_reg
    (show imageDecode 0x4cd = some (.move .b (.mem copyOutput) (.reg .rax), 3) by decide +kernel)
    (state := loaded) rfl loadedImage live rfl (storeAddr _) (fetch (0x4cd, 3) (by simp)) write
  have sourceNext := linked_count
    (show imageDecode 0x4d0 = some (.count true .q (.reg .rsi), 3) by decide +kernel)
    (state := stored) rfl codeAfter live (fetch (0x4d0, 3) (by simp))
  have destNext := linked_count
    (show imageDecode 0x4d3 = some (.count true .q (.reg .r14), 3) by decide +kernel)
    (state := advancedSource) rfl codeAfter live (fetch (0x4d3, 3) (by simp))
  have countNext := linked_count
    (show imageDecode 0x4d6 = some (.count false .q (.reg .r9), 3) by decide +kernel)
    (state := advancedDest) rfl codeAfter live (fetch (0x4d6, 3) (by simp))
  have back := linked_jump
    (show imageDecode 0x4d9 = some (.jump backToBytes, 2) by decide +kernel)
    (state := deducted) rfl codeAfter live (yes := 0x4c1) (by decide +kernel) jumpSafe (fetch (0x4d9, 2) (by simp))
  obtain ⟨out, tail, run, result⟩ := continues next rfl live
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, countState, testedReg,
      linkedRegStore, linkedByteLoad, linkedBranchResult, Regs.get_set_ne, Regs.get_set_same])
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, countState, testedReg,
      linkedRegStore, linkedByteLoad, linkedBranchResult, Regs.get_set_ne, Regs.get_set_same])
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, countState, testedReg,
      linkedRegStore, linkedByteLoad, linkedBranchResult, Regs.get_set_ne, Regs.get_set_same])
    (by
      intro r si dest count accum
      simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, countState, testedReg,
        linkedRegStore, linkedByteLoad, linkedBranchResult, Regs.get_set_ne,
        Ne.symm si, Ne.symm dest, Ne.symm count, Ne.symm accum])
    setByte
    (by simp [next, deducted, advancedDest, advancedSource, stored, loaded, source, tested, countState, testedReg,
      linkedRegStore, linkedByteLoad, linkedBranchResult, Flags.inc, Flags.dec, Flags.logic, Flags.fromResult])
    codeAfter
  refine ⟨out, [observation (.binary .test .q (.reg .r9) (.reg .r9)) 3 state,
    observation (.branch .e 0x81) 6 tested,
    observation (.zeroByte .d .rax (.mem copyInput)) 3 source,
    observation (.move .b (.mem copyOutput) (.reg .rax)) 3 loaded,
    observation (.count true .q (.reg .rsi)) 3 stored,
    observation (.count true .q (.reg .r14)) 3 advancedSource,
    observation (.count false .q (.reg .r9)) 3 advancedDest,
    observation (.jump backToBytes) 2 deducted], tail, rfl, ?_, ?_, result⟩
  · simp only [byteCopyShape, byteCopyGate, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.cons.injEq, observation, traceMark, stackEvent, copy_store_accesses, measure_count_accesses,
      measure_branch_accesses, measure_jump_accesses, measure_binary_regs, copy_zero_accesses, loadAddr, storeAddr]
    simp [pc, tested, source, loaded, stored, advancedSource, advancedDest, deducted, testedReg,
      countState, linkedBranchResult, linkedByteLoad, linkedRegStore, Regs.get_set_ne, Size.bytes]
  · exact runUntilReturn_prepend test (.inl (by decide))
      (runUntilReturn_prepend pass (.inl (by decide))
        (runUntilReturn_prepend load (.inl (by decide))
          (runUntilReturn_prepend store (.inl (by decide))
            (runUntilReturn_prepend sourceNext (.inl (by decide))
              (runUntilReturn_prepend destNext (.inl (by decide))
                (runUntilReturn_prepend countNext (.inl (by decide))
                  (runUntilReturn_prepend back (.inl (by decide)) run)))))))

end Rlp.X86_64
