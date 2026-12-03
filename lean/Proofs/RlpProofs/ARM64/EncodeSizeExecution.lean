import RlpProofs.ARM64.EncodeSizeResult
import RlpProofs.ARM64.EncodeSizeReturn
import RlpProofs.ARM64.MeasureTraceBound
import RlpProofs.ARM64.RetirementProfile
import RlpProofs.ARM64.EncodeSizeDisclosure

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority Preserves)

private theorem result_memory_readable (m : Arm64.Memory) (out : Addr) (result : Result Nat)
    (a : Addr) (n : Nat) (read : m.canRead a n = true) :
    (encodeSizeResultMemory m out result).canRead a n = true := by
  cases result with
  | error _ => exact read
  | ok _ => exact canRead_write64 _ _ _ _ _ read

private theorem result_memory_loaded {prog : Arm64.Program} {m : Arm64.Memory} {out : Addr}
    (result : Result Nat) (mapped : prog.CodeLoaded m) (write : m.canWrite out 8 = true) :
    prog.CodeLoaded (encodeSizeResultMemory m out result) := by
  cases result with
  | error _ => exact mapped
  | ok value => exact codeLoaded_writeSized mapped .X64 out (BitVec.ofNat 64 value) write

private theorem result_memory_outside (m : Arm64.Memory) (out a : Addr) (result : Result Nat)
    (apart : ∀ lane : Fin 8, a ≠ out + BitVec.ofNat 64 lane.val) :
    (encodeSizeResultMemory m out result).read8 a = m.read8 a := by
  cases result with
  | error _ => rfl
  | ok _ => exact read8_write64_outside_ne _ _ _ _ apart

private theorem saved_pair_regs (before after : Arm64.State)
    (same : nonvolatile after = nonvolatile before) :
    after.readReg64 .x19 = before.readReg64 .x19 ∧ after.readReg64 .x20 = before.readReg64 .x20 :=
  ⟨congrFun same ⟨1, by decide⟩, congrFun same ⟨2, by decide⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- The full linked ARM64 wrapper runs to its original caller and produces the
portable result under every schedule preserving the caller's byte grants. -/
theorem encode_size_scheduled_result
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {state : Arm64.State} {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .encodeSize
      (.encodeSize items data scratch output itemsOffset dataOffset records bytes) p auth state)
    (preserves : Preserves (p.footprint (.encodeSize items data scratch output itemsOffset dataOffset records bytes)) external) :
    let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
    ∃ final trace, target.run p auth external call.instructionBound state = some (final, trace) ∧
      trace.length ≤ call.instructionBound ∧ final.status = .Running ∧ final.pc = p.returnAddress ∧
      final.sp = state.sp ∧ call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
      returned p state final ∧ timing state trace ∧
      (external = (fun _ m => m) → ∀ addr, ¬p.stack.Contains addr → ¬scratch.Contains addr →
        ¬output.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      trace = encodeSizeEvents p.code.base state.sp p.stack.base items data scratch output itemsOffset
        dataOffset records bytes ∧ final.readReg64 .x0 = encodeSizeResultStatus
          (rlp_encode_size records bytes scratch.bytes) ∧
      Rlp.Baseline.SafeTrace call p auth [] trace ∧ callsAndEffects .encodeSize state trace ∧
      (∀ region ∈ p.code :: call.inputs, ∀ addr, region.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      (∀ kind, rlp_encode_size records bytes scratch.bytes = .error kind →
        ∀ addr, output.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      ∃ middle, middle = measureCallEvents p.code.base p.stack.base items data scratch itemsOffset dataOffset
        records bytes ∧ MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle ∧
          disclosures call state final trace := by
  let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
  let P := p.footprint call
  let result := rlp_encode_size records bytes scratch.bytes
  let callee := encodeSizeLinkedState p.code.base state
  have native : NativeEntry call p auth state := entry.2.2.2.2
  obtain ⟨⟨itemsAt, dataAt, wf, scratchAt⟩, outputValid, _, outputSize⟩ := entry.2.1
  obtain ⟨_, stackValid, _, _, _, separation, _, readAccess, writeAccess⟩ := entry.2.2.1
  have stackSize : p.stack.bytes = 32 := entry.2.2.2.1
  have originalStack : state.sp + (-32#64) = p.stack.base := by
    rw [native.stackTop, stackSize, BitVec.add_assoc]
    simpa only [show BitVec.ofNat 64 32 + (-32#64) = 0#64 from rfl, BitVec.add_zero]
  have allSep : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := separation.1
  have stackScratch := (List.pairwise_cons.mp allSep).1 scratch (by simp)
  have stackOutput := (List.pairwise_cons.mp allSep).1 output (by simp)
  have scratchOutput := (List.pairwise_cons.mp (List.pairwise_cons.mp allSep).2).1 output (by simp)
  obtain ⟨prologue, start, startCount, nested, scratchArg, outArg, lowered, prologueEvents⟩ :=
    encode_size_linked_call_of_entry entry
  obtain ⟨measured, middle, measurement, middleCount, live, resumePC, measuredStack, regs, vectors,
    mapped, cells, canRead, outcome, canonical, ⟨measureWrites, measureWords⟩, measureAccess, measureCalls, measureStack⟩ := encode_size_measured entry nested
  have sp : measured.sp = p.stack.base := measuredStack.trans lowered
  obtain ⟨scratchPtr, outputPtr⟩ := saved_pair_regs _ _ regs
  have slotRead (enough : scratchSize records.size ≤ scratch.bytes) :
      measured.mem.canRead (scratch.base + 8) 8 = true :=
    canRead _ _ (caller_region_read _ scratch scratchAt.1 nested.scratchRead 8 8 (by
      unfold scratchSize at enough
      have nonempty := wf.nonempty
      omega))
  have slotGrant (enough : scratchSize records.size ≤ scratch.bytes) (lane : Nat) (fits : lane < 8) :
      P (scratch.base + 8 + BitVec.ofNat 64 lane) := by
    rw [BitVec.add_assoc]
    change P (scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 lane))
    rw [← BitVec.ofNat_add]
    exact ⟨scratch, by simp [P, call, Call.mutableRegions],
      caller_region_contains_offset scratch scratchAt.1 (8 + lane) (by
        unfold scratchSize at enough
        have nonempty := wf.nonempty
        omega)⟩
  have outGrant (lane : Nat) (fits : lane < 8) : P (output.base + BitVec.ofNat 64 lane) :=
    ⟨output, by simp [P, call, Call.mutableRegions],
      caller_region_contains_offset output outputValid lane (by omega)⟩
  have writable (a : Addr) (inside : output.Contains a) : measured.mem.canWrite a 1 = true := by
    have before := native.writable a (writeAccess a (.inr ⟨output, by simp [Call.mutableRegions], inside⟩)).2
    have initialWrite : callee.mem.canWrite a 1 = true := by
      rw [encode_size_linked_memory, encode_size_frame_writable]
      exact before
    have same := cells a (fun h => scratchOutput a ⟨h, inside⟩)
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, same] using initialWrite
  have outWrite : measured.mem.canWrite output.base 8 = true := by
    rw [← BitVec.add_zero output.base]
    exact caller_region_write _ output outputValid writable 0 8 (by omega)
  obtain ⟨epilogue, body, compute, bodyCount, epiloguePC, active, epilogueSP, status, memory, computeRegs, computedVectors,
    resultWord, bodyEvents⟩ := encode_size_result wf.nonempty outcome resumePC mapped live nested.code
      (scratchPtr.trans scratchArg) (outputPtr.trans outArg) slotRead outWrite slotGrant outGrant
  have epilogueMapped : (program p.code.base).CodeLoaded epilogue.mem := by
    rw [memory]
    exact result_memory_loaded result mapped outWrite
  have frameByte (i : Nat) (inside : i < 32) :
      epilogue.mem.read8 (p.stack.base + BitVec.ofNat 64 i) =
      callee.mem.read8 (p.stack.base + BitVec.ofNat 64 i) := by
    let a := p.stack.base + BitVec.ofNat 64 i
    have owned : p.stack.Contains a := caller_region_contains_offset p.stack stackValid i (by omega)
    have same : measured.mem.cells a = callee.mem.cells a := cells a (fun h => stackScratch a ⟨owned, h⟩)
    have outside (lane : Fin 8) : a ≠ output.base + BitVec.ofNat 64 lane.val := by
      intro equal
      apply stackOutput a
      refine ⟨owned, ?_⟩
      rw [equal]
      exact caller_region_contains_offset output outputValid lane.val (by have := lane.isLt; omega)
    change epilogue.mem.read8 a = callee.mem.read8 a
    rw [memory, result_memory_outside _ _ _ _ outside]
    simp only [Arm64.Memory.read8, same]
  have frameWord (offset : Nat) (fits : offset + 8 ≤ 32) :
      epilogue.mem.read64 (p.stack.base + BitVec.ofNat 64 offset) =
      callee.mem.read64 (p.stack.base + BitVec.ofNat 64 offset) := by
    apply encode_size_saved_word_agrees
    intro lane width
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frameByte _ (by omega)
  have frameStored := encode_size_frame_words state.mem p.stack.base
    (state.readReg64 .x29) (state.readReg64 .x30) (state.readReg64 .x19) (state.readReg64 .x20)
  have saved : callee.mem = encodeSizeFrameWords state.mem p.stack.base
      (state.readReg64 .x29) (state.readReg64 .x30) (state.readReg64 .x19) (state.readReg64 .x20) := by
    rw [encode_size_linked_memory, originalStack]
  have stackAt : epilogue.sp = p.stack.base := epilogueSP.trans sp
  have epilogueRead (offset : Nat) (fits : offset + 8 ≤ 32) :
      epilogue.mem.canRead (epilogue.sp + BitVec.ofNat 64 offset) 8 = true := by
    rw [stackAt, memory]
    apply result_memory_readable
    apply canRead
    rw [saved]
    apply encode_size_frame_readable
    exact caller_region_read _ p.stack stackValid
      (fun a h => native.readable a (readAccess a (.inr (.inr h)))) offset 8 (by omega)
  have epilogueGrant (lane : Nat) (inside : lane < 32) :
      P (epilogue.sp + BitVec.ofNat 64 lane) := by
    rw [stackAt]
    exact ⟨p.stack, by simp [P, Placement.footprint],
      caller_region_contains_offset p.stack stackValid lane (by omega)⟩
  have w19 : epilogue.mem.read64 (epilogue.sp + 16#64) = state.readReg64 .x19 := by
    rw [stackAt, frameWord 16 (by decide), saved]
    exact frameStored.2.2.1
  have w20 : epilogue.mem.read64 (epilogue.sp + 24#64) = state.readReg64 .x20 := by
    rw [stackAt, frameWord 24 (by decide), saved]
    exact frameStored.2.2.2
  have w29 : epilogue.mem.read64 epilogue.sp = state.readReg64 .x29 := by
    rw [stackAt]
    have value := frameWord 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at value
    rw [value, saved]
    exact frameStored.1
  have w30 : epilogue.mem.read64 (epilogue.sp + 8#64) = p.returnAddress := by
    rw [stackAt, frameWord 8 (by decide), saved]
    exact frameStored.2.1.trans native.savedLink
  have aligned : epilogue.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [stackAt, ← originalStack, ← framePushed_sp]
    exact encode_size_stack_aligned state native.stackAligned
  have readable (offset : Addr) (member : offset ∈ [0#64, 8#64, 16#64, 24#64]) :
      epilogue.mem.canRead (epilogue.sp + offset) 8 = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact epilogueRead 0 (by decide)
    · exact epilogueRead 8 (by decide)
    · exact epilogueRead 16 (by decide)
    · exact epilogueRead 24 (by decide)
  obtain ⟨serial, finish, tail, tailCount, finalPC, finalLive, finalSP, finalMem, finalVectors, finalStatus,
    restore19, restore20, restore29, restore30, restoreOther, exitEvents⟩ :=
    encode_size_epilogue _ _ _ _ epiloguePC epilogueMapped active nested.code aligned readable
      epilogueGrant w19 w20 w29 w30
  let trace := ((prologue ++ middle) ++ body) ++ finish
  have path := ((start.append measurement).append compute).close tail
  have bound : trace.length ≤ call.instructionBound := by
    change trace.length ≤ 2048 * (1 + records.size)
    simp only [trace, List.length_append, startCount, tailCount]
    have children := total_child_iterations wf
    omega
  obtain ⟨final, run, cpu, agrees⟩ :=
    path.scheduled preserves 0 call.instructionBound bound state rfl (fun _ _ => rfl)
  have savedRegs : nonvolatile serial = nonvolatile state := by
    funext i
    let reg := BitVec.ofNat 5 (18 + i.val)
    change serial.readReg64 (.gpr reg) = state.readReg64 (.gpr reg)
    by_cases h19 : reg = 19#5
    · rw [h19]
      exact restore19
    by_cases h20 : reg = 20#5
    · rw [h20]
      exact restore20
    by_cases h29 : reg = 29#5
    · rw [h29]
      exact restore29
    by_cases h30 : reg = 30#5
    · rw [h30]
      exact restore30.trans native.savedLink.symm
    exact (restoreOther reg h19 h20 h29 h30).trans
      ((congrFun computeRegs i).trans ((congrFun regs i).trans
        (encode_size_linked_gpr p.code.base state reg h19 h20 h29 h30)))
  have calleeVectors : callee.vregs = state.vregs := by
    have facts := encode_size_entered_state_facts p.code.base (framePushed state)
    exact facts.2.2.2.2.1.trans (framePushed_vregs state)
  have preservedVectors : serial.vregs = state.vregs :=
    finalVectors.trans (computedVectors.trans (vectors.trans calleeVectors))
  have finalNV : nonvolatile final = nonvolatile state :=
    (congrArg nonvolatile cpu).symm.trans savedRegs
  have finalV : final.vregs = state.vregs :=
    (congrArg Arm64.State.vregs cpu).symm.trans preservedVectors
  have statusLive : final.status = .Running := (congrArg Arm64.State.status cpu).symm.trans finalLive
  have epilogueReturn : final.pc = p.returnAddress := (congrArg Arm64.State.pc cpu).symm.trans finalPC
  have originalSP : final.sp = state.sp := (congrArg Arm64.State.sp cpu).symm.trans
    (finalSP.trans (by rw [stackAt, native.stackTop, stackSize]))
  have abi : returned p state final := ⟨statusLive, epilogueReturn, originalSP, finalNV, finalV⟩
  have serialFrame (addr : Addr) (outsideStack : ¬p.stack.Contains addr)
      (outsideScratch : ¬scratch.Contains addr) (outsideOutput : ¬output.Contains addr) :
      serial.mem.read8 addr = state.mem.read8 addr := by
    have unchangedByCall : measured.mem.read8 addr = callee.mem.read8 addr := by
      change measured.mem.read8 addr = (encodeSizeLinkedState p.code.base state).mem.read8 addr
      simp only [Arm64.Memory.read8, cells addr outsideScratch]
    have unchangedByEntry : callee.mem.read8 addr = state.mem.read8 addr := by
      rw [saved]
      apply encode_size_frame_outside
      intro lane inside equal
      apply outsideStack
      rw [equal]
      exact caller_region_contains_offset p.stack stackValid lane (by omega)
    have outsideStore (lane : Fin 8) : addr ≠ output.base + BitVec.ofNat 64 lane.val := by
      intro equal
      apply outsideOutput
      rw [equal]
      exact caller_region_contains_offset output outputValid lane.val (by have := lane.isLt; omega)
    rw [finalMem, memory, result_memory_outside _ _ _ _ outsideStore, unchangedByCall, unchangedByEntry]
  have frameOnIdentity (identity : external = fun _ m => m) :
      ∀ addr, ¬p.stack.Contains addr → ¬scratch.Contains addr → ¬output.Contains addr →
        final.mem.read8 addr = state.mem.read8 addr := by
    intro addr outsideStack outsideScratch outsideOutput
    rw [identity] at run
    have serialRun := path.identity 0 call.instructionBound bound
    have finalExact : final = serial := congrArg Prod.fst (Option.some.inj (run.symm.trans serialRun))
    rw [finalExact]
    exact serialFrame addr outsideStack outsideScratch outsideOutput
  have codeStatus : final.readReg64 .x0 = encodeSizeResultStatus result :=
    (congrArg (·.readReg64 .x0) cpu).symm.trans (finalStatus.trans status)
  have exactTrace : trace = encodeSizeEvents p.code.base state.sp p.stack.base items data scratch output
      itemsOffset dataOffset records bytes := by
    rw [encodeSizeEvents]
    unfold trace
    rw [prologueEvents, canonical, bodyEvents, exitEvents, lowered, sp, stackAt, native.stackTop, stackSize]
    rfl
  have finalOwned (addr : Addr) (own : P addr) : final.mem.read8 addr = serial.mem.read8 addr := by
    simp only [Arm64.Memory.read8, agrees addr own]
  have scratchOwned (addr : Addr) (inside : scratch.Contains addr) : P addr :=
    ⟨scratch, by simp [P, call, Call.mutableRegions], inside⟩
  have outputOwned (addr : Addr) (inside : output.Contains addr) : P addr :=
    ⟨output, by simp [P, call, Call.mutableRegions], inside⟩
  have beforeScratch (addr : Addr) (inside : scratch.Contains addr) :
      callee.mem.read8 addr = state.mem.read8 addr := by
    rw [saved]
    apply encode_size_frame_outside
    intro lane fits equal
    apply stackScratch addr
    refine ⟨?_, inside⟩
    rw [equal]
    exact caller_region_contains_offset p.stack stackValid lane (by omega)
  have afterScratch (addr : Addr) (inside : scratch.Contains addr) :
      final.mem.read8 addr = measured.mem.read8 addr := by
    rw [finalOwned addr (scratchOwned addr inside), finalMem, memory]
    apply result_memory_outside
    intro lane equal
    apply scratchOutput addr
    refine ⟨inside, ?_⟩
    rw [equal]
    exact caller_region_contains_offset output outputValid lane.val (by have := lane.isLt; omega)
  have scratchEffects : MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle := by
    refine ⟨measureWrites.exactSlots, ?_, ?_⟩
    · intro addr inside unchanged
      exact (afterScratch addr inside).trans
        ((measureWrites.unchanged addr (scratchOwned addr inside) unchanged).trans (beforeScratch addr inside))
    · intro addr written
      obtain ⟨event, member, store⟩ := List.mem_flatMap.mp written
      have scratchAddr := measureAccess.writes event member addr store
      obtain ⟨i, lane, place, value⟩ := measureWrites.value addr written
      exact ⟨i, lane, place, (afterScratch addr scratchAddr).trans value⟩
  have rejectedOutput (error : ∃ kind, result = .error kind) (addr : Addr) (inside : output.Contains addr) :
      final.mem.read8 addr = state.mem.read8 addr := by
    obtain ⟨kind, rejected⟩ := error
    have noScratch : ¬scratch.Contains addr := fun h => scratchOutput addr ⟨h, inside⟩
    have same := cells addr noScratch
    have unchanged : callee.mem.read8 addr = state.mem.read8 addr := by
      rw [saved]
      apply encode_size_frame_outside
      intro lane fits equal
      apply stackOutput addr
      refine ⟨?_, inside⟩
      rw [equal]
      exact caller_region_contains_offset p.stack stackValid lane (by omega)
    rw [finalOwned addr (outputOwned addr inside), finalMem, memory]
    change (encodeSizeResultMemory measured.mem output.base result).read8 addr = _
    rw [rejected, encodeSizeResultMemory]
    have unchangedByLeaf : measured.mem.read8 addr = (encodeSizeLinkedState p.code.base state).mem.read8 addr := by
      simp only [Arm64.Memory.read8, same]
    exact unchangedByLeaf.trans unchanged
  have readonlyFrame (r : Region) (member : r ∈ p.code :: call.inputs) (addr : Addr) (inside : r.Contains addr) :
      final.mem.read8 addr = state.mem.read8 addr := by
    have owned : P addr := by
      refine ⟨r, ?_, inside⟩
      rcases List.mem_cons.mp member with rfl | used
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl used)))
    rw [finalOwned addr owned]
    apply serialFrame
    · exact fun h => separation.2 p.stack (by simp) r member addr ⟨h, inside⟩
    · exact fun h => separation.2 scratch (by simp [call, Call.mutableRegions]) r member addr ⟨h, inside⟩
    · exact fun h => separation.2 output (by simp [call, Call.mutableRegions]) r member addr ⟨h, inside⟩
  have allAccess : AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call p.stack) [] trace := by
    unfold trace
    rw [prologueEvents, bodyEvents, sp, exitEvents, stackAt, native.stackTop, stackSize]
    exact encode_size_access (base := p.code.base) (sp := p.stack.base + BitVec.ofNat 64 32)
      (itemsOffset := itemsOffset) (dataOffset := dataOffset) wf stackValid stackSize outputValid
      outputSize measureAccess measureWrites
  have stackSafety : StackTrace p.stack trace := by
    unfold trace
    rw [prologueEvents, bodyEvents, sp, exitEvents, stackAt, native.stackTop, stackSize]
    exact encode_size_stack_trace stackSize rfl
      (fun e member => (measureStack e member).trans lowered) (fun _ member => encode_size_result_stack member)
  have safe : Rlp.Baseline.SafeTrace call p auth [] trace :=
    path.wrapper_safety entry.2.2.1 native.codeSize allAccess stackSafety
  have calls : callsAndEffects .encodeSize state trace := by
    unfold trace
    rw [prologueEvents, bodyEvents, sp, exitEvents, stackAt, native.stackTop, stackSize]
    -- The public top-of-stack given by the ABI is the pre- and post-return SP.
    have top : state.sp = p.stack.base + BitVec.ofNat 64 32 := by rw [native.stackTop, stackSize]
    rw [← top]
    exact encode_size_calls native.pc nested.pc measureCalls scratch output.base records bytes
  have measuredCapacity (addr : Addr) (written : addr ∈ middle.flatMap (·.writes)) :
      scratchSize records.size ≤ scratch.bytes := by
    by_contra! short
    have slots := (measureWrites.exactSlots addr).mp written
    rw [measureCallCutoff, if_pos short] at slots
    obtain ⟨i, lo, hi, _⟩ := slots
    omega
  have actualWords : StoredMeasureWords scratch records bytes final middle := by
    intro addr wrote
    obtain ⟨i, lane, position, original⟩ := measureWords addr wrote
    have enough := measuredCapacity addr wrote
    have inScratch := measure_slot_grant scratchAt.1 enough
      (records := records)
    refine ⟨i, lane, position, ⟨original.1, fun k => ?_⟩⟩
    have inside : scratch.Contains (scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + k.val)) :=
      inScratch _ ⟨i.val, Nat.zero_le _, i.isLt, k.val, k.isLt, rfl⟩
    exact (afterScratch _ inside).trans (original.2 k)
  have correct : call.resultAt (machineMemory final) (final.readReg64 .x0).toNat := by
    rw [codeStatus]
    cases resultEq : result with
    | error kind =>
      change rlp_encode_size records bytes scratch.bytes = .error kind at resultEq
      rw [Call.resultAt, resultEq]
      cases kind <;> rfl
    | ok size =>
      have word := resultWord size resultEq
      change rlp_encode_size records bytes scratch.bytes = .ok size at resultEq
      rw [Call.resultAt, resultEq]
      refine ⟨rfl, ⟨word.1, fun lane => ?_⟩⟩
      have owned := outGrant lane.val lane.isLt
      let addr := output.base + BitVec.ofNat 64 lane.val
      have same : final.mem.read8 addr = serial.mem.read8 addr := by
        simp only [Arm64.Memory.read8, agrees addr owned]
      have expected := word.2 lane
      change epilogue.mem.read8 (output.base + BitVec.ofNat 64 (0 + lane.val)) = _ at expected
      rw [Nat.zero_add] at expected
      change final.mem.read8 (output.base + BitVec.ofNat 64 (0 + lane.val)) = _
      rw [Nat.zero_add]
      change final.mem.read8 addr = _
      rw [same, finalMem]
      exact expected

  have disclosed : disclosures call state final trace := by
    unfold trace
    rw [prologueEvents, bodyEvents, exitEvents, sp, stackAt, native.stackTop, stackSize]
    have original : state.sp = p.stack.base + BitVec.ofNat 64 32 := by rw [native.stackTop, stackSize]
    rw [← original]
    exact encode_size_disclosures entry correct finalNV finalV actualWords scratchEffects
  exact ⟨final, trace, run, bound, statusLive, epilogueReturn, originalSP, correct, abi,
    path.linked_timing native.loaded, frameOnIdentity, exactTrace, codeStatus, safe, calls, readonlyFrame,
    fun kind rejected => rejectedOutput ⟨kind, rejected⟩,
      ⟨middle, canonical.trans (by rw [lowered]), scratchEffects, disclosed⟩⟩

end Rlp.ARM64
