import RlpProofs.ARM64.EncodeDisclosure

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement Event)
open Crypto.Baseline (Region Authority Preserves)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Every permitted external schedule retires the same complete linked path
and transports the portable result and all borrowed machine state. -/
theorem encode_scheduled_result
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State} {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .encode
      (.encode items data scratch output itemsOffset dataOffset records bytes) p authority state)
    (preserves : Preserves (p.footprint (.encode items data scratch output itemsOffset dataOffset records bytes)) external) :
    let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
    ∃ final trace, target.run p authority external call.instructionBound state = some (final,trace) ∧
      trace.length ≤ call.instructionBound ∧ returned p state final ∧
      call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧ timing state trace ∧
      trace = encodeEvents p.code.base state.sp p.stack.base items data scratch output itemsOffset dataOffset records bytes ∧
      (external = (fun _ m => m) → ∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬output.Contains a →
        final.mem.read8 a = state.mem.read8 a) ∧
      Rlp.Baseline.SafeTrace call p authority [] trace ∧ callsAndEffects .encode state trace ∧
      disclosures call state final trace ∧
      (∀ a, output.Contains a → ¬encodeWrittenOutput records bytes scratch output a →
        final.mem.read8 a = state.mem.read8 a) ∧
      (∀ r ∈ p.code :: call.inputs, ∀ a, r.Contains a → final.mem.read8 a = state.mem.read8 a) ∧
      ∃ middle, MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  let P := p.footprint call
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨serial, trace, path, cost, abi, result, observations, frame, outputFrame,
    middle, measureEvents, scratchEffects, words, access, stack, nestedCalls⟩ := encode_serial entry
  obtain ⟨final, run, cpu, agrees⟩ := path.scheduled preserves 0 call.instructionBound cost state rfl (fun _ _ => rfl)
  obtain ⟨live,pc,sp,nv,vectors⟩ := abi
  have resultReg : final.readReg64 .x0 = serial.readReg64 .x0 := (congrArg (·.readReg64 .x0) cpu).symm
  have regs : nonvolatile final = nonvolatile state := (congrArg nonvolatile cpu).symm.trans nv
  have simd : final.vregs = state.vregs := (congrArg Arm64.State.vregs cpu).symm.trans vectors
  have kept (a : Addr) (belongs : P a) : final.mem.read8 a = serial.mem.read8 a := by
    simp only [Arm64.Memory.read8, agrees a belongs]
  have mutable (r : Region) (h : r ∈ call.mutableRegions) (a : Addr) (inside : r.Contains a) : P a :=
    ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h))), inside⟩
  have ownScratch (a : Addr) (inside : scratch.Contains a) : P a :=
    mutable scratch (by simp [call, Call.mutableRegions]) a inside
  have ownOut (a : Addr) (inside : output.Contains a) : P a :=
    mutable output (by simp [call, Call.mutableRegions]) a inside
  have corrected : call.resultAt (machineMemory final) (final.readReg64 .x0).toNat := by
    rw [resultReg]
    exact call.resultAt_transport entry.2.1 result (fun r member a inside => (kept a (mutable r member a inside)).symm)
  have scratchWritten (a : Addr) (wrote : a ∈ middle.flatMap (·.writes)) : scratch.Contains a := by
    obtain ⟨e,h,w⟩ := List.mem_flatMap.mp wrote
    exact access.writes e h a w
  have enoughScratch (a : Addr) (wrote : a ∈ middle.flatMap (·.writes)) :
      scratchSize records.size ≤ scratch.bytes := by
    by_contra! short
    have h := (scratchEffects.exactSlots a).mp wrote
    rw [measureCallCutoff, if_pos short] at h
    obtain ⟨i,lo,hi,_⟩ := h
    omega
  have scratchValid : scratch.Valid := entry.2.1.1.2.2.2.1
  have finalWords : StoredMeasureWords scratch records bytes final middle := by
    intro a wrote
    obtain ⟨i,lane,whereAt,word⟩ := words a wrote
    refine ⟨i,lane,whereAt,⟨word.1,fun k => ?_⟩⟩
    have realSlot := measure_slot_grant scratchValid (enoughScratch a wrote) (records:=records)
      _ ⟨i.val,Nat.zero_le _,i.isLt,k.val,k.isLt,rfl⟩
    exact (kept _ (ownScratch _ realSlot)).trans (word.2 k)
  have effects : MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle := by
    refine ⟨scratchEffects.exactSlots, ?_, ?_⟩
    · intro a inside unwritten
      exact (kept a (ownScratch a inside)).trans (scratchEffects.unchanged a inside unwritten)
    · intro a written
      obtain ⟨i,lane,whereAt,value⟩ := scratchEffects.value a written
      exact ⟨i,lane,whereAt,(kept a (ownScratch a (scratchWritten a written))).trans value⟩
  have stackSize : p.stack.bytes = 48 := entry.2.2.2.1
  have top : state.sp = p.stack.base+48#64 := by rw [native.stackTop, stackSize] <;> rfl
  have safe : Rlp.Baseline.SafeTrace call p authority [] trace :=
    path.wrapper_safety entry.2.2.1 native.codeSize
      (observations.symm ▸ encode_access_trace entry measureEvents access effects)
      (observations.symm ▸ encode_stack_trace entry.2.2.2.1 top (measureEvents ▸ stack))
  have calls : callsAndEffects .encode state trace := by
    rw [observations]
    have linkedPC : (encodeEntryState p.code.base state).pc = p.code.base+0x240#64 := rfl
    exact encode_calls native.pc linkedPC (measureEvents ▸ nestedCalls)
  have disclosed : disclosures call state final trace := by
    rw [observations]
    exact encode_disclosures entry corrected regs simd measureEvents finalWords effects
  refine ⟨final, trace, run, cost, ⟨(congrArg Arm64.State.status cpu).symm.trans live,
    (congrArg Arm64.State.pc cpu).symm.trans pc, (congrArg Arm64.State.sp cpu).symm.trans sp, regs, simd⟩,
    corrected, path.linked_timing native.loaded, observations, ?_, safe, calls, disclosed, ?_, ?_, middle, effects⟩
  · intro identity
    rw [identity] at run
    have serialRun := path.identity 0 call.instructionBound cost
    have exactFinal : final = serial := congrArg Prod.fst (Option.some.inj (run.symm.trans serialRun))
    rw [exactFinal]
    exact frame
  · intro a inside outside
    exact (kept a (ownOut a inside)).trans (outputFrame a inside outside)
  · intro r member a inside
    have owned : P a := by
      refine ⟨r, ?_, inside⟩
      rcases List.mem_cons.mp member with rfl | used
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl used)))
    have sep := entry.2.2.1.2.2.2.2.2.1
    rw [kept a owned]
    apply frame a
    · exact fun h => sep.2 p.stack (by simp) r member a ⟨h,inside⟩
    · exact fun h => sep.2 scratch (by simp [call,Call.mutableRegions]) r member a ⟨h,inside⟩
    · exact fun h => sep.2 output (by simp [call,Call.mutableRegions]) r member a ⟨h,inside⟩

end Rlp.ARM64
