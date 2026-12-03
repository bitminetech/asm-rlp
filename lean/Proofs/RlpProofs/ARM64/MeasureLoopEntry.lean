import RlpProofs.Region
import RlpProofs.ARM64.MeasureLoop
import Proofs.ARM64.ImportedCallerEntry

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region Authority)

/-- The measure loop borrows the declared input regions and scratch slots.
This interface also applies when the caller is another linked routine. -/
theorem measure_loop_memory_of_layout
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {state : Arm64.State} {P : Addr → Prop}
    (layout : (Call.measure items data scratch itemsOffset dataOffset records bytes).valid (machineMemory state))
    (capacity : scratchSize records.size ≤ scratch.bytes)
    (apartItems : scratch.Disjoint items)
    (apartData : scratch.Disjoint data)
    (inputRead : ∀ a, (Call.measure items data scratch itemsOffset dataOffset records bytes).inputReadable a →
      state.mem.canRead a 1 = true)
    (scratchRead : ∀ a, scratch.Contains a → state.mem.canRead a 1 = true)
    (scratchWrite : ∀ a, scratch.Contains a → state.mem.canWrite a 1 = true)
    (itemsGrant : ∀ a, items.Contains a → P a)
    (dataGrant : ∀ a, data.Contains a → P a)
    (scratchGrant : ∀ a, scratch.Contains a → P a) :
    MeasureLoopMemory items.base (data.base + BitVec.ofNat 64 dataOffset) scratch itemsOffset
      records bytes state.mem ∧
    (∀ i, i < records.size → ∀ lane, lane < 32 →
      ¬scratch.Contains (items.base + BitVec.ofNat 64 (itemsOffset + 32 * i + lane))) ∧
    (∀ i, i < records.size → (recordAt records i).kind = .bytes →
      (recordAt records i).length = 1 →
      ¬scratch.Contains (data.base + BitVec.ofNat 64 dataOffset +
        BitVec.ofNat 64 (recordAt records i).offset)) ∧
    MeasureIterationGrants P
      items.base (data.base + BitVec.ofNat 64 dataOffset) scratch itemsOffset records := by
  obtain ⟨itemsAt, bytesAt, wf, sizedScratch⟩ := layout
  obtain ⟨⟨itemsSized, _, _, itemsFits, _, _⟩, itemsWords⟩ := itemsAt
  obtain ⟨⟨dataSized, _, _, dataFits, _, _⟩, dataBytes⟩ := bytesAt
  have dataIndex (i : Nat) (inside : i < records.size)
      (kind : (recordAt records i).kind = .bytes) (one : (recordAt records i).length = 1) :
      (recordAt records i).offset < bytes.size := by
    have span := (wf.record i inside).2.2
    rw [kind] at span
    have := span.2
    omega
  have regionItem : (Region.mk (items.base + BitVec.ofNat 64 itemsOffset) (32 * records.size)).Valid :=
    (subregion itemsSized.1 itemsFits (by have := wf.nonempty; omega)).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i inside
    have value := itemsWords ⟨i, inside⟩
    simpa [machineMemory, recordAt, Array.getElem?_eq_getElem inside] using value
  · intro i inside lane member
    have laneFits : lane + 8 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide
    change state.mem.canRead (items.base + BitVec.ofNat 64 (itemsOffset + 32 * i + lane)) 8 = true
    rw [Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
    apply caller_region_read _ _ regionItem _ (32 * i + lane) 8 (by change 32 * i + lane + 8 ≤ 32 * records.size; omega)
    intro a contained
    exact inputRead a (.inl (.inr contained))
  · intro i inside kind one
    have byteInside := dataIndex i inside kind one
    let j := (recordAt records i).offset
    have regionData : (Region.mk (data.base + BitVec.ofNat 64 dataOffset) (1 * bytes.size)).Valid :=
      (subregion dataSized.1 dataFits (by omega)).1
    change state.mem.canRead (data.base + BitVec.ofNat 64 dataOffset + BitVec.ofNat 64 j) 1 = true ∧
      (state.mem.read8 (data.base + BitVec.ofNat 64 dataOffset + BitVec.ofNat 64 j)).toNat = bytes[j]!.toNat
    constructor
    · have contains := caller_region_contains_offset _ regionData j (by change j < 1 * bytes.size; dsimp [j]; omega)
      exact inputRead _ (.inr (.inr contains))
    · have value := dataBytes ⟨j, byteInside⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, getElem!_pos bytes j byteInside]
      exact congrArg BitVec.toNat value
  · intro i inside
    exact caller_region_read _ scratch sizedScratch.1
      scratchRead (8 + 8 * i) 8
      (by unfold scratchSize at capacity; omega)
  · intro i inside
    exact caller_region_write _ scratch sizedScratch.1
      scratchWrite (8 + 8 * i) 8
      (by unfold scratchSize at capacity; omega)
  · intro i inside lane laneFits h
    exact apartItems _ ⟨h, caller_region_contains_offset _ itemsSized.1 _ (by omega)⟩
  · intro i inside kind one h
    have byteInside := dataIndex i inside kind one
    apply apartData _ ⟨h, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ dataSized.1 _ (by omega)
  · constructor
    · intro i inside lane laneFits
      exact itemsGrant _ (caller_region_contains_offset items itemsSized.1 _ (by omega))
    · intro i inside lane laneFits
      exact scratchGrant _ (caller_region_contains_offset scratch sizedScratch.1 _
        (by unfold scratchSize at capacity; omega))
    · intro i inside kind one
      have byteInside := dataIndex i inside kind one
      apply dataGrant
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset data dataSized.1 _ (by omega)


/-- Caller permissions and the portable layout provide the exact loop reads
and writes, along with separation from the scratch stores. -/
theorem measure_loop_memory_of_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Rlp.Baseline.Placement}
    {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (capacity : scratchSize records.size ≤ scratch.bytes) :
    MeasureLoopMemory items.base (data.base + BitVec.ofNat 64 dataOffset) scratch itemsOffset
      records bytes state.mem ∧
    (∀ i, i < records.size → ∀ lane, lane < 32 →
      ¬scratch.Contains (items.base + BitVec.ofNat 64 (itemsOffset + 32 * i + lane))) ∧
    (∀ i, i < records.size → (recordAt records i).kind = .bytes →
      (recordAt records i).length = 1 →
      ¬scratch.Contains (data.base + BitVec.ofNat 64 dataOffset +
        BitVec.ofNat 64 (recordAt records i).offset)) ∧
    MeasureIterationGrants (place.footprint (.measure items data scratch itemsOffset dataOffset records bytes))
      items.base (data.base + BitVec.ofNat 64 dataOffset) scratch itemsOffset records := by
  have native : NativeEntry _ place authority state := entry.2.2.2.2
  obtain ⟨_, _, _, _, _, separation, _, readable, writable⟩ := entry.2.2.1
  have separated := separation.2
  have apartItems : scratch.Disjoint items :=
    separated scratch (by simp [Call.mutableRegions]) items (by simp [Call.inputs])
  have apartData : scratch.Disjoint data :=
    separated scratch (by simp [Call.mutableRegions]) data (by simp [Call.inputs])
  have writeGrant (a : Addr) (h : scratch.Contains a) :=
    writable a (.inr ⟨scratch, by simp [Call.mutableRegions], h⟩)
  exact measure_loop_memory_of_layout entry.2.1 capacity apartItems apartData
    (fun a h => native.readable a (readable a (.inl h)))
    (fun a h => native.readable a (writeGrant a h).1)
    (fun a h => native.writable a (writeGrant a h).2)
    (fun a h => ⟨items, by simp [Call.inputs], h⟩)
    (fun a h => ⟨data, by simp [Call.inputs], h⟩)
    (fun a h => ⟨scratch, by simp [Call.mutableRegions], h⟩)

/-- The actual entry loads and successful capacity check initialize the reverse
loop with the caller's model-backed pointers and preserved input bytes. -/
theorem measure_setup_of_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Rlp.Baseline.Placement}
    {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (capacity : scratchSize records.size ≤ scratch.bytes) :
    ∃ initial, Arm64.Steps (program place.code.base) state initial ∧
      initial.pc = place.code.base + 0x270 ∧ initial.status = .Running ∧
      initial.mem = state.mem ∧ initial.sp = state.sp ∧
      initial.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset ∧
      initial.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset ∧
      initial.readReg64 .x6 = scratch.base + 8 ∧
      initial.readReg64 .x7 = BitVec.ofNat 64 records.size ∧
      initial.readReg64 .x30 = place.returnAddress ∧ records.size < wordLimit := by
  obtain ⟨itemsLayout, _, _, scratchLayout⟩ := entry.2.1
  obtain ⟨itemsSized, _, _, itemSpan, _, _⟩ := itemsLayout.1
  have native : NativeEntry _ place authority state := entry.2.2.2.2
  have scratchBound : scratch.bytes < 2 ^ 64 := scratchLayout.2.2.2.1
  have itemsBound : items.bytes < 2 ^ 64 := itemsSized.2.2.2.1
  have countFits : records.size < 2 ^ 64 := by omega
  obtain ⟨prepared, head, tableReg, countReg, dataReg, scratchReg, bound⟩ := measure_loads_of_entry entry
  obtain ⟨checked, cmp, memComp, liveComp, spComp, _, branch, retained⟩ :=
    measure_capacity_check head.pc (head.memory.symm ▸ native.loaded) head.status bound
  have noShort : ¬(prepared.readReg64 .x6).toNat < 8 + 8 * (prepared.readReg64 .x4).toNat := by
    rw [scratchReg, countReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt scratchBound,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFits]
    exact Nat.not_lt_of_ge capacity
  rw [if_neg noShort] at branch
  have memory := memComp.trans head.memory
  obtain ⟨initial, init, next, active, memInit, spInit, _, initialized⟩ :=
    measure_initialize_cursor branch (memory.symm ▸ native.loaded) liveComp
  have wholeMem := memInit.trans memory
  have argument : state.readReg64 .x2 = scratch.base :=
    native.arguments ⟨2, by change 2 < 3; decide⟩
  have scratchPtr : checked.readReg64 .x2 = scratch.base :=
    (retained 2 (by decide)).trans (head.scratchPtr.trans argument)
  let readings := (checked.writeReg64 .x6 (checked.readReg64 .x2 + 8)).writeReg64 .x7
      (checked.readReg64 .x4)
  have read r : initial.readReg64 (.gpr r) = readings.readReg64 (.gpr r) := by
    simp only [Arm64.State.readReg64, readings, initialized]
  have initialCount : initial.readReg64 .x7 = BitVec.ofNat 64 records.size := by
    rw [show initial.readReg64 .x7 = readings.readReg64 .x7 from read 7]
    simpa (config := {decide := true}) [readings, Arm64.Reg.x7] using
      (retained 4 (by decide)).trans countReg
  have initialItems : initial.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset := by
    rw [show initial.readReg64 .x3 = readings.readReg64 .x3 from read 3]
    simpa (config := {decide := true}) [readings, Arm64.Reg.x3, Arm64.Reg.x6, Arm64.Reg.x7] using
      (retained 3 (by decide)).trans tableReg
  have initialData : initial.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset := by
    rw [show initial.readReg64 .x5 = readings.readReg64 .x5 from read 5]
    simpa (config := {decide := true}) [readings, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7] using
      (retained 5 (by decide)).trans dataReg
  have initialScratch : initial.readReg64 .x6 = scratch.base + 8 := by
    rw [show initial.readReg64 .x6 = readings.readReg64 .x6 from read 6]
    simp (config := {decide := true}) [readings, Arm64.Reg.x6, Arm64.Reg.x7, scratchPtr]
  have initialLink : initial.readReg64 .x30 = place.returnAddress := by
    rw [show initial.readReg64 .x30 = readings.readReg64 .x30 from read 30]
    have loadedLink : prepared.readReg64 .x30 = state.readReg64 .x30 :=
      congrFun head.preserved ⟨12, by decide⟩
    simpa (config := {decide := true}) [readings, Arm64.Reg.x30, Arm64.Reg.x6, Arm64.Reg.x7] using
      (retained 30 (by decide)).trans (loadedLink.trans native.savedLink)

  exact ⟨initial, steps_then head.executed (steps_then cmp init), next, active, wholeMem,
    spInit.trans (spComp.trans head.stack), initialItems, initialData, initialScratch,
    initialCount, initialLink, countFits⟩

/-- A representable reference root and sufficient scratch yield success from
the portable ARM64 caller entry through the original caller return. -/
theorem measure_success_of_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Rlp.Baseline.Placement}
    {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (capacity : scratchSize records.size ≤ scratch.bytes)
    (rootFits : subtreeLength records bytes 0 < wordLimit) :
    ∃ final, Arm64.Steps (program place.code.base) state final ∧ final.status = .Running ∧
      final.pc = place.returnAddress ∧ final.sp = state.sp ∧
      (Call.measure items data scratch itemsOffset dataOffset records bytes).resultAt
        (machineMemory final) (final.readReg64 .x0).toNat ∧
      ∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr := by
  obtain ⟨_, _, wf, scratchLayout⟩ := entry.2.1
  have native : NativeEntry _ place authority state := entry.2.2.2.2
  obtain ⟨initial, setup, next, active, wholeMem, stack, initialItems, initialData, initialScratch,
    initialCount, initialLink, countFits⟩ := measure_setup_of_entry entry capacity
  have lengthsFit i (inside : i < records.size) :
      subtreeLength records bytes i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root wf i inside) rootFits
  obtain ⟨layout, outsideItems, outsideLeaf, _⟩ := measure_loop_memory_of_entry entry capacity
  obtain ⟨final, loop, live, ret, status, sp, suffix, frame, header⟩ :=
    measure_loop_success wf countFits lengthsFit scratchLayout.1 capacity outsideItems outsideLeaf
      (wholeMem.symm ▸ layout) next (wholeMem.symm ▸ native.loaded) active
      initialItems initialData initialScratch initialCount initialLink
  refine ⟨final, steps_then setup loop, live, ret,
    sp.trans stack, ?_, ?_⟩
  · rw [status]
    have ok : rlp_measure records bytes scratch.bytes = .ok (lengths records bytes) := by
      rw [measure_sufficient records bytes scratch.bytes capacity]
      exact if_neg (Nat.not_le_of_lt rootFits)
    simp only [Call.resultAt, ok]
    refine ⟨rfl, ⟨scratchLayout.1, scratchLayout.2.1, scratchLayout.2.2.1, ?_⟩,
      (by simpa using capacity), ?_⟩
    · refine ⟨scratchLayout.2.2.2.1, fun k => ?_⟩
      simp only [machineMemory, Nat.zero_add]
      rw [header k, wholeMem]
      simpa only [Nat.zero_add] using scratchLayout.2.2.2.2 k
    · intro i
      have inside : i.val < records.size := by simpa only [lengths_size] using i.isLt
      have slot := suffix i.val (by omega) inside
      simpa [subtreeLength, machineMemory, Array.getElem?_eq_getElem i.isLt] using slot
  · intro addr outside
    rw [frame addr outside, wholeMem]

end Rlp.ARM64
