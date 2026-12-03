import RlpProofs.ARM64.MeasureProtectedEntry
import RlpProofs.ARM64.MeasureProtectedLoop
import RlpProofs.ARM64.MeasureTraceBound
import RlpProofs.ARM64.MeasureFlow

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event Placement)
open Crypto.Baseline (Region Authority Preserves)

/-- With representable lengths and sufficient scratch, the actual scheduled
ARM64 loop produces the reference layout within the caller's instruction bound. -/
theorem measure_success_scheduled
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Placement}
    {authority : Authority} {state : Arm64.State}
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (capacity : scratchSize records.size ≤ scratch.bytes)
    (rootFits : subtreeLength records bytes 0 < wordLimit)
    (preserves : Preserves (place.footprint (.measure items data scratch itemsOffset dataOffset records bytes)) external) :
    let call := Call.measure items data scratch itemsOffset dataOffset records bytes
    ∃ final trace, target.run place authority external call.instructionBound state = some (final, trace) ∧
      trace.length ≤ call.instructionBound ∧ final.status = .Running ∧ final.pc = place.returnAddress ∧
      final.sp = state.sp ∧ call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
      (∀ addr, place.footprint call addr → ¬scratch.Contains addr →
        final.mem.read8 addr = state.mem.read8 addr) ∧
      returned place state final ∧ callsAndEffects .measure state trace ∧ timing state trace ∧
      Rlp.Baseline.SafeTrace call place authority [] trace ∧ disclosures call state final trace ∧
      (external = (fun _ m => m) → ∀ addr, ¬scratch.Contains addr →
        final.mem.read8 addr = state.mem.read8 addr) ∧
      MeasurePublicWriteEffects (place.footprint call) scratch records bytes state final trace ∧
      trace = measureSetupEvents place.code.base state.sp items.base data.base scratch.base ++
        measureLoopEvents place.code.base state.sp items.base (data.base + BitVec.ofNat 64 dataOffset)
          scratch.base itemsOffset records bytes records.size := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  let P := place.footprint call
  obtain ⟨_, _, wf, scratchLayout⟩ := entry.2.1
  have native : NativeEntry call place authority state := entry.2.2.2.2
  obtain ⟨initial, setup, path, setupCount, next, active, memory, stack, initialItems, initialData,
    initialScratch, initialCount, initialLink, countFits, code, _, _, setupAccess, setupWrites, setupEvents⟩ :=
    measure_protected_setup entry capacity
  have lengthsFit i (inside : i < records.size) :
      subtreeLength records bytes i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root wf i inside) rootFits
  obtain ⟨layout, outsideItems, outsideLeaf, grants⟩ := measure_loop_memory_of_entry entry capacity
  obtain ⟨serial, loopEvents, loopPath, loopCount, live, ret, status, sp, suffix, frame, header, bodyAccess, bodyRange, bodyEvents⟩ :=
    measure_loop_protected_success wf countFits lengthsFit scratchLayout.1 capacity outsideItems outsideLeaf
      (memory.symm ▸ layout) next (memory.symm ▸ native.loaded) active code grants
      initialItems initialData initialScratch initialCount initialLink
  have bound := measure_trace_budget_le wf items data scratch itemsOffset dataOffset
  let trace := setup ++ loopEvents
  have budget : trace.length ≤ call.instructionBound := by
    change measureTraceBudget records ≤ call.instructionBound at bound
    simp only [trace, List.length_append, setupCount]
    unfold measureTraceBudget at bound
    omega
  have protectedRun := path.close loopPath
  obtain ⟨registers, vectors, confined, stableTime⟩ :=
    protected_measure_path_profile protectedRun native.loaded native.pc native.savedLink
  obtain ⟨final, run, cpu, cells⟩ :=
    protectedRun.scheduled preserves 0 call.instructionBound budget state rfl (fun _ _ => rfl)
  have sameBytes (addr : Addr) (owned : P addr) : final.mem.read8 addr = serial.mem.read8 addr := by
    simp only [Arm64.Memory.read8, cells addr owned]
  have good (offset : Nat) (value : Nat) (inside : offset + 8 ≤ scratch.bytes)
      (word : WordAt serial.mem.read8 scratch.base offset value) :
      WordAt final.mem.read8 scratch.base offset value := by
    refine ⟨word.1, fun k => ?_⟩
    have h : P (scratch.base + BitVec.ofNat 64 (offset + k.val)) :=
      ⟨scratch, by simp [P, call, Call.mutableRegions], caller_region_contains_offset scratch
        scratchLayout.1 (offset + k.val) (by have := k.isLt; omega)⟩
    exact (sameBytes _ h).trans (word.2 k)
  have writeStatus : final.readReg64 .x0 = 0#64 :=
    (congrArg (·.readReg64 .x0) cpu).symm.trans status
  have result : call.resultAt (machineMemory final) (final.readReg64 .x0).toNat := by
    have ok : rlp_measure records bytes scratch.bytes = .ok (lengths records bytes) := by
      rw [measure_sufficient records bytes scratch.bytes capacity]
      exact if_neg (Nat.not_le_of_lt rootFits)
    rw [writeStatus]
    simp only [call, Call.resultAt, ok]
    refine ⟨rfl, ⟨scratchLayout.1, scratchLayout.2.1, scratchLayout.2.2.1, ?_⟩,
      (by simpa using capacity), ?_⟩
    · apply good 0 scratch.bytes (by simpa using scratchLayout.2.2.1)
      refine ⟨scratchLayout.2.2.2.1, fun k => ?_⟩
      simp only [Nat.zero_add]
      rw [header k, memory]
      simpa only [Nat.zero_add] using scratchLayout.2.2.2.2 k
    · intro i
      have inside : i.val < records.size := by simpa only [lengths_size] using i.isLt
      have measured := suffix i.val (by omega) inside
      have readable : 8 + 8 * i.val + 8 ≤ scratch.bytes := by unfold scratchSize at capacity; omega
      simpa [subtreeLength, machineMemory, Array.getElem?_eq_getElem i.isLt] using
        good (8 + 8 * i.val) _ readable measured
  have storedValues : ∀ e ∈ trace, ∀ addr ∈ e.writes, ∃ i : Fin records.size,
      ∃ lane, lane < 8 ∧ addr = scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane) ∧
        WordAt (machineMemory final) scratch.base (8 + 8 * i.val) (subtreeLength records bytes i.val) := by
    intro e member addr write
    have made : WritesTo setup (fun _ => False) :=
      WritesTo.of_flatMap setupWrites (by simp)
    rcases List.mem_append.mp member with prior | body
    · exact (made e prior addr write).elim
    · obtain ⟨i, _, inside, lane, fits, value⟩ := bodyAccess.writes e body addr write
      have slotFits : 8 + 8 * i + 8 ≤ scratch.bytes := by unfold scratchSize at capacity; omega
      exact ⟨⟨i, inside⟩, lane, fits, value, good _ _ slotFits (suffix i (by omega) inside)⟩
  refine ⟨final, trace, run, budget, (congrArg Arm64.State.status cpu).symm.trans live,
    (congrArg Arm64.State.pc cpu).symm.trans ret, (congrArg Arm64.State.sp cpu).symm.trans (sp.trans stack), result, ?_, ?_⟩
  · intro addr owned outside
    exact (sameBytes addr owned).trans ((frame addr outside).trans (congrArg (·.read8 addr) memory))

  · have saved : nonvolatile final = nonvolatile state :=
      (congrArg nonvolatile cpu).symm.trans registers
    have simd : final.vregs = state.vregs := (congrArg Arm64.State.vregs cpu).symm.trans vectors
    refine ⟨⟨(congrArg Arm64.State.status cpu).symm.trans live,
        (congrArg Arm64.State.pc cpu).symm.trans ret, (congrArg Arm64.State.sp cpu).symm.trans (sp.trans stack),
        saved, simd⟩, confined, stableTime, ?_, ?_, ?_, ?_, ?_⟩
    · have grants : AccessTrace (measureAbiReadable call) scratch.Contains [] loopEvents :=
        bodyAccess.mono (measure_input_grant entry) (measure_slot_grant scratchLayout.1 capacity)
      exact measure_trace_safe entry protectedRun (setupAccess.append (by simpa [setupWrites] using grants))
    · exact measure_disclosures result saved simd scratchLayout.1 capacity storedValues
    · intro identity addr outside
      rw [identity] at run
      have expected := protectedRun.identity 0 call.instructionBound budget
      have equal : final = serial := congrArg Prod.fst (Option.some.inj (run.symm.trans expected))
      rw [equal]
      exact (frame addr outside).trans (congrArg (·.read8 addr) memory)

    · constructor
      · intro addr
        rw [List.flatMap_append, setupWrites, List.nil_append]
        have zero : measureStoreCutoff records bytes records.size = 0 := cutoff_zero lengthsFit
        rw [measureCallCutoff, if_neg (Nat.not_lt_of_ge capacity), zero]
        exact bodyRange addr
      · intro addr protectedByte unwritten
        have unchanged := protected_measure_path_unwritten protectedRun
          (by decide : 0x240 ∈ measureOffsets) native.pc native.savedLink addr unwritten
        have observed : final.mem.read8 addr = serial.mem.read8 addr := by
          simp only [Arm64.Memory.read8, cells addr protectedByte]
        exact observed.trans unchanged
      · intro addr written
        obtain ⟨ev, member, wrote⟩ := List.mem_flatMap.mp written
        obtain ⟨i, lane, width, address, word⟩ := storedValues ev member addr wrote
        refine ⟨i, ⟨lane, width⟩, address, ?_⟩
        rw [address]
        exact word.2 ⟨lane, width⟩

    · change setup ++ loopEvents = _
      rw [setupEvents, bodyEvents, stack]

end Rlp.ARM64
