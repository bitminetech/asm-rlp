import RlpProofs.ARM64.MeasureProtectedEntry
import RlpProofs.ARM64.MeasureProtectedLoop
import RlpProofs.ARM64.MeasureTraceBound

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
        final.mem.read8 addr = state.mem.read8 addr) := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  let P := place.footprint call
  obtain ⟨_, _, wf, scratchLayout⟩ := entry.2.1
  have native : NativeEntry call place authority state := entry.2.2.2.2
  obtain ⟨initial, setup, path, setupCount, next, active, memory, stack, initialItems, initialData,
    initialScratch, initialCount, initialLink, countFits, code, _, _⟩ :=
    measure_protected_setup entry capacity
  have lengthsFit i (inside : i < records.size) :
      subtreeLength records bytes i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root wf i inside) rootFits
  obtain ⟨layout, outsideItems, outsideLeaf, grants⟩ := measure_loop_memory_of_entry entry capacity
  obtain ⟨serial, loopEvents, loopPath, loopCount, live, ret, status, sp, suffix, frame, header⟩ :=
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
  refine ⟨final, trace, run, budget, (congrArg Arm64.State.status cpu).symm.trans live,
    (congrArg Arm64.State.pc cpu).symm.trans ret, (congrArg Arm64.State.sp cpu).symm.trans (sp.trans stack), ?_, ?_⟩
  · have ok : rlp_measure records bytes scratch.bytes = .ok (lengths records bytes) := by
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
  · intro addr owned outside
    exact (sameBytes addr owned).trans ((frame addr outside).trans (congrArg (·.read8 addr) memory))

end Rlp.ARM64
