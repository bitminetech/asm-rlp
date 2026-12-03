import RlpProofs.ARM64.MeasureScheduled

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Rlp.Baseline (Event)

/-- Facts about an actual nested call to the linked measurement leaf. The
argument layout, ISA permissions and caller's byte grants are independent
of the address held in the architectural link register. -/
structure MeasureCallEntry (P : Addr → Prop) (base link : Addr)
    (items data scratch : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) (s : Arm64.State) : Prop where
  layout : (Call.measure items data scratch itemsOffset dataOffset records bytes).valid (machineMemory s)
  pc : s.pc = base + 0x240
  loaded : (program base).CodeLoaded s.mem
  running : s.status = .Running
  code : CodeProtected P base
  itemsArgument : s.readReg64 .x0 = items.base
  dataArgument : s.readReg64 .x1 = data.base
  scratchArgument : s.readReg64 .x2 = scratch.base
  savedLink : s.readReg64 .x30 = link
  readable : ∀ addr, measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes) addr →
    s.mem.canRead addr 1 = true
  scratchRead : ∀ a, scratch.Contains a → s.mem.canRead a 1 = true
  scratchWrite : ∀ a, scratch.Contains a → s.mem.canWrite a 1 = true
  itemsGrant : ∀ a, items.Contains a → P a
  dataGrant : ∀ a, data.Contains a → P a
  scratchGrant : ∀ a, scratch.Contains a → P a
  apartItems : scratch.Disjoint items
  apartData : scratch.Disjoint data

private theorem measure_call_memory {P : Addr → Prop} {base callee : Addr}
    {s t : Arm64.State} {head tail : List Event} {scratch : Region}
    {records : Array Record} {cutoff : Nat}
    (path : ProtectedPath P base callee s (head ++ tail) t)
    (pc : s.pc = base + 0x240) (link : s.readReg64 .x30 = callee)
    (headWrites : head.flatMap (·.writes) = [])
    (tailRange : ∀ addr, addr ∈ tail.flatMap (·.writes) ↔
      writtenSlotRange scratch.base cutoff records.size addr)
    (valid : scratch.Valid) (enough : scratchSize records.size ≤ scratch.bytes) :
    (∀ addr, ¬scratch.Contains addr → t.mem.cells addr = s.mem.cells addr) ∧
    (∀ addr count, s.mem.canRead addr count = true → t.mem.canRead addr count = true) := by
  have start : 0x240 ∈ measureOffsets := by decide
  refine ⟨?_, protected_measure_path_readable path start pc link⟩
  intro addr outside
  apply protected_measure_path_unwritten_cell path start pc link addr
  rw [List.flatMap_append, headWrites, List.nil_append, tailRange]
  intro written
  obtain ⟨i, _, inside, lane, fits, address⟩ := written
  exact outside (measure_slot_grant valid enough addr ⟨i, Nat.zero_le _, inside, lane, fits, address⟩)

def StoredMeasureWords (scratch : Region) (records : Array Record) (bytes : ByteArray)
    (state : Arm64.State) (trace : List Event) : Prop :=
  ∀ addr ∈ trace.flatMap (·.writes), ∃ i : Fin records.size, ∃ lane : Fin 8,
    addr = scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane.val) ∧
      WordAt state.mem.read8 scratch.base (8 + 8 * i.val) (subtreeLength records bytes i.val)

private theorem measure_call_effects {P : Addr → Prop} {base callee : Addr}
    {s t : Arm64.State} {head tail : List Event} {scratch : Region}
    {records : Array Record} {bytes : ByteArray} {first : Nat}
    (path : ProtectedPath P base callee s (head ++ tail) t)
    (pc : s.pc = base + 0x240) (link : s.readReg64 .x30 = callee)
    (headWrites : head.flatMap (·.writes) = [])
    (tailRange : ∀ addr, addr ∈ tail.flatMap (·.writes) ↔
      writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size addr)
    (suffix : ScratchSuffix t.mem scratch records bytes first)
    (writes : WritesTo tail (measureSuffixByte scratch.base records first)) :
    MeasurePublicWriteEffects P scratch records bytes s t (head ++ tail) ∧
      StoredMeasureWords scratch records bytes t (head ++ tail) := by
  have stored : StoredMeasureWords scratch records bytes t (head ++ tail) := by
    intro addr wrote
    rw [List.flatMap_append, headWrites, List.nil_append] at wrote
    obtain ⟨event, member, address⟩ := List.mem_flatMap.mp wrote
    obtain ⟨i, lower, inside, lane, fits, rfl⟩ := writes event member addr address
    exact ⟨⟨i, inside⟩, ⟨lane, fits⟩, rfl, suffix i lower inside⟩
  refine ⟨⟨?_, ?_, ?_⟩, stored⟩
  · intro addr
    simpa only [List.flatMap_append, headWrites, List.nil_append] using tailRange addr
  · intro addr _ absent
    exact protected_measure_path_unwritten path (by decide : 0x240 ∈ measureOffsets) pc link addr absent
  · intro addr wrote
    obtain ⟨i, lane, eq, word⟩ := stored addr wrote
    refine ⟨i, lane, eq, ?_⟩
    rw [eq]
    exact word.2 lane


private theorem measure_call_access {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {m : Crypto.Baseline.Memory} {setup loop : List Event}
    (layout : (Call.measure items data scratch itemsOffset dataOffset records bytes).valid m)
    (enough : scratchSize records.size ≤ scratch.bytes)
    (header : AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
      scratch.Contains [] setup)
    (noWrites : setup.flatMap (·.writes) = [])
    (body : AccessTrace (measureInputByte items.base (data.base + BitVec.ofNat 64 dataOffset) itemsOffset records)
      (measureSuffixByte scratch.base records 0) [] loop) :
    AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
      scratch.Contains [] (setup ++ loop) := by
  obtain ⟨_, _, _, sized⟩ := layout
  exact header.append (by
    simpa only [noWrites, List.nil_append] using body.mono
      (measure_input_grant_of_layout layout) (measure_slot_grant sized.1 enough))

/-- A nested call that measures successfully returns to the real continuation,
leaves the caller's frame intact, and initializes every measured scratch word. -/
theorem measure_call_success
    {P : Addr → Prop} {base callee caller : Addr}
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {state : Arm64.State}
    (entry : MeasureCallEntry P base callee items data scratch itemsOffset dataOffset records bytes state)
    (different : callee ≠ caller)
    (capacity : scratchSize records.size ≤ scratch.bytes)
    (rootFits : subtreeLength records bytes 0 < wordLimit) :
    ∃ final trace, ProtectedPrefix P base caller state trace final ∧
      trace.length ≤ 15 + 24 * records.size + 9 * childIterations records records.size ∧
      final.status = .Running ∧ final.pc = callee ∧ final.readReg64 .x0 = 0#64 ∧
      final.sp = state.sp ∧ nonvolatile final = nonvolatile state ∧ final.vregs = state.vregs ∧
      ScratchSuffix final.mem scratch records bytes 0 ∧
      (∀ addr, ¬scratch.Contains addr → final.mem.cells addr = state.mem.cells addr) ∧
      (∀ addr count, state.mem.canRead addr count = true → final.mem.canRead addr count = true) ∧
      trace = measureCallEvents base state.sp items data scratch itemsOffset dataOffset records bytes ∧
      (MeasurePublicWriteEffects P scratch records bytes state final trace ∧
        StoredMeasureWords scratch records bytes final trace) ∧
      AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
        scratch.Contains [] trace ∧ callsAndEffects .measure state trace ∧
      (∀ e ∈ trace, e.sp = state.sp) := by
  obtain ⟨_, _, wf, scratchLayout⟩ := entry.layout
  obtain ⟨initial, setup, head, headCount, next, active, memory, stack, table, payload,
    slot, count, link, countFits, code, _, _, headAccess, headWrites, headEvents⟩ := measure_protected_setup_of_layout
      entry.layout entry.pc entry.loaded entry.running entry.code entry.itemsArgument
      entry.dataArgument entry.scratchArgument entry.savedLink entry.readable entry.itemsGrant
      entry.dataGrant entry.scratchGrant capacity
  obtain ⟨input, outsideItems, outsideLeaf, grants⟩ := measure_loop_memory_of_layout
    entry.layout capacity entry.apartItems entry.apartData (fun a h => entry.readable a (.inl h))
    entry.scratchRead entry.scratchWrite entry.itemsGrant entry.dataGrant entry.scratchGrant
  have lengthsFit i (inside : i < records.size) : subtreeLength records bytes i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root wf i inside) rootFits
  obtain ⟨final, loop, tail, tailCount, live, ret, status, sp, suffix, _, _, bodyAccess, tailRange, tailEvents⟩ :=
    measure_loop_protected_success wf countFits lengthsFit scratchLayout.1 capacity outsideItems
      outsideLeaf (memory.symm ▸ input) next (memory.symm ▸ entry.loaded) active code grants
      table payload slot count link
  have path := head.close tail
  have start : 0x240 ∈ measureOffsets := by decide
  obtain ⟨registers, vectors, observed⟩ :=
    protected_measure_path_frame path (by decide : 0x240 ∈ measureOffsets) entry.pc entry.savedLink
  obtain ⟨_, _, calls, _⟩ := protected_measure_path_profile path entry.loaded entry.pc entry.savedLink
  have stackEvents (event : Event) (member : event ∈ _) : event.sp = state.sp :=
    (observed event member).choose_spec.2.2.2
  have nested := protected_measure_call_return path start entry.pc entry.savedLink different
  obtain ⟨cells, read⟩ := measure_call_memory path entry.pc entry.savedLink headWrites tailRange scratchLayout.1 capacity
  refine ⟨final, setup ++ loop, nested, ?_, live, ret, status, sp.trans stack, registers, vectors, suffix,
    cells, read, ?_, ?_, measure_call_access entry.layout capacity headAccess headWrites bodyAccess, calls, stackEvents⟩
  · simp only [List.length_append, headCount]
    omega
  · rw [headEvents, tailEvents, stack, measureCallEvents, if_neg (Nat.not_lt_of_ge capacity)]
  · apply measure_call_effects path entry.pc entry.savedLink headWrites _ suffix bodyAccess.writes
    have emptyCutoff : measureStoreCutoff records bytes records.size = 0 := cutoff_zero lengthsFit
    simpa only [measureCallCutoff, if_neg (Nat.not_lt_of_ge capacity), emptyCutoff] using tailRange

/-- The nested leaf also returns to its actual continuation when the scratch
loan is too small. No scratch or frame bytes are changed. -/
theorem measure_call_short
    {P : Addr → Prop} {base callee caller : Addr}
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {state : Arm64.State}
    (entry : MeasureCallEntry P base callee items data scratch itemsOffset dataOffset records bytes state)
    (different : callee ≠ caller) (short : scratch.bytes < scratchSize records.size) :
    ∃ final trace, ProtectedPrefix P base caller state trace final ∧ trace.length = 12 ∧
      final.status = .Running ∧ final.pc = callee ∧ final.readReg64 .x0 = 1#64 ∧
      final.sp = state.sp ∧ nonvolatile final = nonvolatile state ∧ final.vregs = state.vregs ∧
      final.mem = state.mem ∧
      trace = measureCallEvents base state.sp items data scratch itemsOffset dataOffset records bytes ∧
      (MeasurePublicWriteEffects P scratch records bytes state final trace ∧
        StoredMeasureWords scratch records bytes final trace) ∧
      AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
        scratch.Contains [] trace ∧ callsAndEffects .measure state trace ∧
      (∀ e ∈ trace, e.sp = state.sp) := by
  obtain ⟨prepared, first, head, headCount, loaded, _, _, _, _, _, countNat, scratchNat, countFits,
    code, firstAccess, firstEvents⟩ := measure_loads_trace_of_layout (ret := callee)
      entry.layout entry.pc entry.loaded entry.running entry.code entry.itemsArgument entry.dataArgument
      entry.scratchArgument entry.readable entry.itemsGrant entry.dataGrant entry.scratchGrant
  obtain ⟨checked, middle, capacityPath, capacityCount, same, active, stack, saved, _, next, middleAccess, middleEvents, _⟩ :=
    measure_capacity_trace (ret := callee) loaded.pc (loaded.memory.symm ▸ entry.loaded)
      loaded.status (countNat.symm ▸ countFits) code
  have atReturn : checked.pc = base + BitVec.ofNat 64 MeasureExit.insufficientScratch.offset := by
    rw [next, countNat, scratchNat, if_pos (show scratch.bytes < 8 + 8 * records.size from short)]
    rfl
  have linked : checked.readReg64 .x30 = callee :=
    (congrFun (saved.trans loaded.preserved) ⟨12, by decide⟩).trans entry.savedLink
  obtain ⟨final, last, exit⟩ := measure_return_trace .insufficientScratch atReturn
    ((same.trans loaded.memory).symm ▸ entry.loaded) active code
  have path : ProtectedPath P base callee state ((first ++ middle) ++ last) final :=
    (head.append capacityPath).close (linked ▸ exit.path)
  have start : 0x240 ∈ measureOffsets := by decide
  have nested := protected_measure_call_return path start entry.pc entry.savedLink different
  obtain ⟨registers, vectors, observed⟩ :=
    protected_measure_path_frame path (by decide : 0x240 ∈ measureOffsets) entry.pc entry.savedLink
  obtain ⟨_, _, calls, _⟩ := protected_measure_path_profile path entry.loaded entry.pc entry.savedLink
  have stackEvents (event : Event) (member : event ∈ _) : event.sp = state.sp :=
    (observed event member).choose_spec.2.2.2
  refine ⟨final, _, nested, by simp [headCount, capacityCount, exit.steps], exit.running, exit.pc.trans linked,
    exit.code, exit.stack.trans (stack.trans loaded.stack), registers, vectors,
    exit.memory.trans (same.trans loaded.memory), ?_, ?_, ?_, calls, stackEvents⟩
  · rw [measureCallEvents, if_pos short, shortMeasureEvents, firstEvents, middleEvents, exit.observations,
      stack.trans loaded.stack, loaded.stack]
  · have noStores : ((first ++ middle) ++ last).flatMap (·.writes) = [] := by
      rw [List.flatMap_append, List.flatMap_append]
      rw [List.flatMap_eq_nil_iff.mpr (fun e h => (firstAccess e h).1),
        List.flatMap_eq_nil_iff.mpr (fun e h => (middleAccess e h).2),
        List.flatMap_eq_nil_iff.mpr exit.writes]
      rfl
    refine ⟨⟨?_, fun addr _ _ => congrArg (·.read8 addr) (exit.memory.trans (same.trans loaded.memory)), ?_⟩, ?_⟩
    · rw [measureCallCutoff, if_pos short]
      exact written_slots_empty noStores
    · intro addr member
      rw [noStores] at member
      cases member
    · intro addr member
      rw [noStores] at member
      cases member
  · have headAccess : AccessTrace
        (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
        scratch.Contains [] first := by
      rw [firstEvents]
      exact measure_entry_accesses_of_layout entry.layout
    have middleTrace : AccessTrace
        (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
        scratch.Contains [] middle :=
      AccessTrace.of_bounds (.no_reads (fun e h => (middleAccess e h).1))
        (.of_flatMap (List.flatMap_eq_nil_iff.mpr (fun e h => (middleAccess e h).2)) (by simp))
    have tailTrace : AccessTrace
        (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
        scratch.Contains [] last :=
      AccessTrace.of_bounds (.no_reads exit.reads)
        (.of_flatMap (List.flatMap_eq_nil_iff.mpr exit.writes) (by simp))
    have emptyFirst := List.flatMap_eq_nil_iff.mpr (fun e h => (firstAccess e h).1)
    have emptyMiddle := List.flatMap_eq_nil_iff.mpr (fun e h => (middleAccess e h).2)
    exact (headAccess.append (by simpa only [emptyFirst, List.nil_append] using middleTrace)).append
      (by simpa only [List.flatMap_append, emptyFirst, emptyMiddle, List.nil_append] using tailTrace)

/-- An overflowing measurement returns status 7 to the real continuation
and leaves the caller's frame and immutable inputs intact. -/
theorem measure_call_overflow
    {P : Addr → Prop} {base callee caller : Addr}
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {state : Arm64.State}
    (entry : MeasureCallEntry P base callee items data scratch itemsOffset dataOffset records bytes state)
    (different : callee ≠ caller)
    (capacity : scratchSize records.size ≤ scratch.bytes)
    (rootOverflow : wordLimit ≤ subtreeLength records bytes 0) :
    ∃ final trace, ProtectedPrefix P base caller state trace final ∧
      trace.length ≤ 15 + 24 * records.size + 9 * childIterations records records.size ∧
      final.status = .Running ∧ final.pc = callee ∧ final.readReg64 .x0 = 7#64 ∧
      final.sp = state.sp ∧ nonvolatile final = nonvolatile state ∧ final.vregs = state.vregs ∧
      (∀ addr, ¬scratch.Contains addr → final.mem.cells addr = state.mem.cells addr) ∧
      (∀ addr count, state.mem.canRead addr count = true → final.mem.canRead addr count = true) ∧
      trace = measureCallEvents base state.sp items data scratch itemsOffset dataOffset records bytes ∧
      (MeasurePublicWriteEffects P scratch records bytes state final trace ∧
        StoredMeasureWords scratch records bytes final trace) ∧
      AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
        scratch.Contains [] trace ∧ callsAndEffects .measure state trace ∧
      (∀ e ∈ trace, e.sp = state.sp) := by
  obtain ⟨_, _, wf, scratchLayout⟩ := entry.layout
  obtain ⟨initial, setup, head, headCount, next, active, memory, stack, table, payload,
    slot, count, link, countFits, code, _, _, headAccess, headWrites, headEvents⟩ := measure_protected_setup_of_layout
      entry.layout entry.pc entry.loaded entry.running entry.code entry.itemsArgument
      entry.dataArgument entry.scratchArgument entry.savedLink entry.readable entry.itemsGrant
      entry.dataGrant entry.scratchGrant capacity
  obtain ⟨input, outsideItems, outsideLeaf, grants⟩ := measure_loop_memory_of_layout
    entry.layout capacity entry.apartItems entry.apartData (fun a h => entry.readable a (.inl h))
    entry.scratchRead entry.scratchWrite entry.itemsGrant entry.dataGrant entry.scratchGrant
  obtain ⟨final, loop, tail, tailCount, live, ret, status, sp, _, bodyAccess, ⟨first, suffix, writes⟩, tailRange, tailEvents⟩ :=
    measure_loop_protected_overflow wf countFits rootOverflow scratchLayout.1 capacity outsideItems
      outsideLeaf (memory.symm ▸ input) next (memory.symm ▸ entry.loaded) active code grants
      table payload slot count link
  have path := head.close tail
  have start : 0x240 ∈ measureOffsets := by decide
  obtain ⟨registers, vectors, observed⟩ :=
    protected_measure_path_frame path (by decide : 0x240 ∈ measureOffsets) entry.pc entry.savedLink
  obtain ⟨_, _, calls, _⟩ := protected_measure_path_profile path entry.loaded entry.pc entry.savedLink
  have stackEvents (event : Event) (member : event ∈ _) : event.sp = state.sp :=
    (observed event member).choose_spec.2.2.2
  have nested := protected_measure_call_return path start entry.pc entry.savedLink different
  obtain ⟨cells, read⟩ := measure_call_memory path entry.pc entry.savedLink headWrites tailRange scratchLayout.1 capacity
  refine ⟨final, setup ++ loop, nested, ?_, live, ret, status, sp.trans stack, registers, vectors,
    cells, read, ?_, ?_, measure_call_access entry.layout capacity headAccess headWrites bodyAccess, calls, stackEvents⟩
  · simp only [List.length_append, headCount]
    omega
  · rw [headEvents, tailEvents, stack, measureCallEvents, if_neg (Nat.not_lt_of_ge capacity)]
  · apply measure_call_effects path entry.pc entry.savedLink headWrites _ suffix writes
    simpa only [measureCallCutoff, if_neg (Nat.not_lt_of_ge capacity)] using tailRange

end Rlp.ARM64
