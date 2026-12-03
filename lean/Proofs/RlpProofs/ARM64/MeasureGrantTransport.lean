import RlpProofs.ARM64.MeasureLoopEntry
import RlpProofs.ARM64.MeasureFlow
import RlpProofs.ARM64.MeasureTraceEntry

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement Event SafeTrace StackAccess)
open Crypto.Baseline (Region Authority)

def measureAbiReadable (c : Call) (a : Addr) : Prop := c.inputReadable a ∨ c.headerReadable a

/-- The observed record and singleton bytes are within the declared layout. -/
theorem measure_input_grant_of_layout
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {m : Crypto.Baseline.Memory}
    (layout : (Call.measure items data scratch itemsOffset dataOffset records bytes).valid m) :
    ∀ addr, measureInputByte items.base (data.base + BitVec.ofNat 64 dataOffset) itemsOffset records addr →
      measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes) addr := by
  obtain ⟨itemsAt, dataAt, wf, _⟩ := layout
  obtain ⟨itemsSized, _, _, itemExtent, _, _⟩ := itemsAt.1
  obtain ⟨dataSized, _, _, dataExtent, _, _⟩ := dataAt.1
  intro a read
  rcases read with recordsRead | payloadRead
  · obtain ⟨i, inside, lane, width, rfl⟩ := recordsRead
    have valid : (Region.mk (items.base + BitVec.ofNat 64 itemsOffset) (32 * records.size)).Valid :=
      (subregion itemsSized.1 itemExtent (by have := wf.nonempty; omega)).1
    have h := caller_region_contains_offset _ valid (32 * i + lane)
      (by change 32 * i + lane < 32 * records.size; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact Or.inl (Or.inl (Or.inr (by simpa [Nat.add_assoc] using h)))
  · obtain ⟨i, inside, kind, one, rfl⟩ := payloadRead
    have span := (wf.record i inside).2.2
    rw [kind] at span
    have within := span.2
    have byteInside : (recordAt records i).offset < bytes.size := by omega
    have valid : (Region.mk (data.base + BitVec.ofNat 64 dataOffset) (1 * bytes.size)).Valid :=
      (subregion dataSized.1 dataExtent (by omega)).1
    exact Or.inl (Or.inr (Or.inr (caller_region_contains_offset _ valid _
      (by change (recordAt records i).offset < 1 * bytes.size; omega))))

/-- The record and singleton read grants are exactly the caller's declared
table and payload extents. -/
theorem measure_input_grant
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Placement}
    {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state) :
    ∀ addr, measureInputByte items.base (data.base + BitVec.ofNat 64 dataOffset) itemsOffset records addr →
      measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes) addr :=
  measure_input_grant_of_layout entry.2.1

theorem measure_slot_grant {scratch : Region} {records : Array Record}
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes) :
    ∀ addr, measureSuffixByte scratch.base records 0 addr → scratch.Contains addr := by
  intro a written
  obtain ⟨i, _, inside, lane, width, rfl⟩ := written
  exact caller_region_contains_offset scratch valid _ (by unfold scratchSize at capacity; omega)

/-- The six header retirements read the ABI headers and write nothing. -/
theorem measure_entry_accesses_of_layout
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {base sp : Addr}
    {m : Crypto.Baseline.Memory} {writable : Addr → Prop}
    (layout : (Call.measure items data scratch itemsOffset dataOffset records bytes).valid m) :
    AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
      writable [] (measureEntryEvents base sp items.base data.base scratch.base) := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  obtain ⟨itemsAt, dataAt, _, scratchAt⟩ := layout
  obtain ⟨itemsSized, itemsLower, _, itemExtent, _, _⟩ := itemsAt.1
  obtain ⟨dataSized, dataLower, _, dataExtent, _, _⟩ := dataAt.1
  have itemsHeader : (Region.mk items.base 24).Valid := by
    have valid := itemsSized.1
    unfold Region.Valid at valid ⊢
    change items.base.toNat + 24 ≤ 2 ^ 64
    omega
  have dataHeader : (Region.mk data.base 24).Valid := by
    have valid := dataSized.1
    unfold Region.Valid at valid ⊢
    change data.base.toNat + 24 ≤ 2 ^ 64
    omega
  have scratchHeader : (Region.mk scratch.base 8).Valid := by
    have valid := scratchAt.1
    unfold Region.Valid at valid ⊢
    change scratch.base.toNat + 8 ≤ 2 ^ 64
    have := scratchAt.2.2.1
    omega
  have itemRead (off : Nat) (bound : off + 8 ≤ 24) :
      ∀ a ∈ measureByteRange (items.base + BitVec.ofNat 64 off) 8, measureAbiReadable call a := by
    intro a h
    obtain ⟨lane, fits, rfl⟩ := measure_range_member h
    exact Or.inl (Or.inl (Or.inl (caller_region_contains_offset _ itemsHeader _ (by change off + lane < 24; omega))))
  have dataRead : ∀ a ∈ measureByteRange (data.base + 8) 8, measureAbiReadable call a := by
    intro a h
    have same : a ∈ measureByteRange (data.base + BitVec.ofNat 64 8) 8 := h
    obtain ⟨lane, fits, rfl⟩ := measure_range_member same
    exact .inl (.inr (.inl (caller_region_contains_offset _ dataHeader _ (by change 8 + lane < 24; omega))))
  have scratchRead : ∀ a ∈ measureByteRange scratch.base 8, measureAbiReadable call a := by
    intro a h
    obtain ⟨lane, fits, rfl⟩ := List.mem_map.mp h
    exact .inr (caller_region_contains_offset _ scratchHeader lane (List.mem_range.mp fits))
  apply AccessTrace.of_bounds
  · intro e member a read
    simp only [measureEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (itemRead 8 (by decide) a read)
    · exact (List.not_mem_nil read).elim
    · exact .inl (itemRead 16 (by decide) a read)
    · exact .inl (dataRead a read)
    · exact (List.not_mem_nil read).elim
    · exact .inl (scratchRead a read)
  · intro e member a write
    simp only [measureEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (List.not_mem_nil write).elim

/-- The common protected setup reads the four headers, and writes nothing. -/
theorem measure_entry_accesses
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State} {writable : Addr → Prop}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state) :
    AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
      writable [] (measureEntryEvents p.code.base state.sp items.base data.base scratch.base) :=
  measure_entry_accesses_of_layout entry.2.1

/-- The checked input and scratch access trace transfers to the baseline
read/write/initialization and code authority grants. -/
theorem measure_trace_safe
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state serial : Arm64.State} {trace : List Event}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state)
    (path : ProtectedPath (p.footprint (.measure items data scratch itemsOffset dataOffset records bytes))
      p.code.base p.returnAddress state trace serial)
    (accesses : AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
      scratch.Contains [] trace) :
    SafeTrace (.measure items data scratch itemsOffset dataOffset records bytes) p authority [] trace := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  have native : NativeEntry call p authority state := entry.2.2.2.2
  have zero : p.stack.bytes = 0 := entry.2.2.2.1
  have atStack : state.sp = p.stack.base := by simpa [zero] using native.stackTop
  obtain ⟨codeValid, _, _, _, _, _, codeExec, inputRead, scratchRW⟩ := entry.2.2.1
  obtain ⟨_, _, observed⟩ := protected_measure_path_frame path (by decide : 0x240 ∈ measureOffsets)
    native.pc native.savedLink
  have sound {events : List Event} (written : List Addr)
      (placed : ∀ e ∈ events, ∃ off ∈ measureOffsets, e.pc = p.code.base + BitVec.ofNat 64 off ∧
        e.fetched = measureByteRange e.pc 4 ∧ e.sp = state.sp)
      (grants : AccessTrace (measureAbiReadable call) scratch.Contains written events)
      (initialWrites : ∀ a ∈ written, scratch.Contains a) :
      SafeTrace call p authority written events := by
    induction events generalizing written with
    | nil => trivial
    | cons event rest ih =>
      obtain ⟨off, inside, pc, fetched, stack⟩ := placed event List.mem_cons_self
      obtain ⟨reads, writes, later⟩ := grants
      have count : off + 4 ≤ p.code.bytes := by
        rw [native.codeSize, imageBytes_eq]
        obtain ⟨j, h, rfl⟩ := List.mem_map.mp inside
        have := List.mem_range.mp h
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [fetched]
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), by simp⟩
      · intro a h
        rw [fetched, pc] at h
        obtain ⟨lane, fits, rfl⟩ := measure_range_member h
        have borrowed := caller_region_contains_offset p.code codeValid (off + lane) (by omega)
        exact ⟨borrowed, codeExec _ borrowed⟩
      · intro a h
        rcases reads a h with input | initialized
        · exact ⟨inputRead a (input.elim Or.inl (Or.inr ∘ Or.inl)), input.elim Or.inl (Or.inr ∘ Or.inl)⟩
        · have scratch := initialWrites a initialized
          exact ⟨(scratchRW a (.inr ⟨_, by simp [call, Call.mutableRegions], scratch⟩)).1,
            .inr (.inr (.inr initialized))⟩
      · intro a h
        have grant : ∃ w ∈ call.mutableRegions, w.Contains a :=
          ⟨scratch, by simp [call, Call.mutableRegions], writes a h⟩
        exact ⟨(scratchRW a (.inr grant)).2, .inr grant⟩
      · unfold StackAccess
        rw [stack, atStack, BitVec.sub_self, zero]
        refine ⟨by decide, ?_⟩
        intro a _ inside
        unfold Region.Contains at inside
        rw [zero, Nat.add_zero] at inside
        omega
      · exact ih _ (fun e h => placed e (List.mem_cons_of_mem _ h)) later
          (fun a h => (List.mem_append.mp h).elim (writes a) (initialWrites a))
  exact sound [] observed accesses (by simp)

theorem measure_disclosures {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {before after : Arm64.State} {trace : List Event}
    (correct : (Call.measure items data scratch itemsOffset dataOffset records bytes).resultAt
      (machineMemory after) (after.readReg64 .x0).toNat)
    (saved : nonvolatile after = nonvolatile before) (vectors : after.vregs = before.vregs)
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (written : ∀ e ∈ trace, ∀ addr ∈ e.writes, ∃ i : Fin records.size,
      ∃ lane, lane < 8 ∧ addr = scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane) ∧
        WordAt (machineMemory after) scratch.base (8 + 8 * i.val) (subtreeLength records bytes i.val)) :
    disclosures (.measure items data scratch itemsOffset dataOffset records bytes) before after trace := by
  refine ⟨correct, saved, vectors, ?_, ?_⟩
  · intro e member addr write _
    obtain ⟨i, lane, fits, eq, word⟩ := written e member addr write
    have length : 8 + 8 * i.val + 8 ≤ scratch.bytes := by
      have := i.isLt
      unfold scratchSize at capacity
      omega
    have slotValid := (subregion valid length (by decide : 0 < 8)).1
    refine ⟨i, ?_, ?_⟩
    · have address : scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane) =
          scratch.base + BitVec.ofNat 64 (8 + 8 * i.val) + BitVec.ofNat 64 lane := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [eq, address]
      exact caller_region_contains_offset _ slotValid lane fits
    · have inside : i.val < (lengths records bytes).size := by simpa only [lengths_size] using i.isLt
      simpa [subtreeLength, getElem!_pos (lengths records bytes) i.val inside,
        Array.getElem?_eq_getElem inside] using word
  · intro e member addr write
    obtain ⟨i, lane, fits, eq, _⟩ := written e member addr write
    have used : 8 < scratch.bytes := by
      have := i.isLt
      unfold scratchSize at capacity
      omega
    have endSafe : 8 + (scratch.bytes - 8) ≤ scratch.bytes := by omega
    have regionValid : (Region.mk (scratch.base + 8) (scratch.bytes - 8)).Valid :=
      (subregion valid endSafe (by omega : 0 < scratch.bytes - 8)).1
    have span : 8 * i.val + lane < scratch.bytes - 8 := by
      have := i.isLt
      unfold scratchSize at capacity
      omega
    have inside := caller_region_contains_offset _ regionValid (8 * i.val + lane) span
    change (Region.mk (scratch.base + 8) (scratch.bytes - 8)).Contains _ at inside
    rw [BitVec.add_assoc] at inside
    change (Region.mk (scratch.base + 8) (scratch.bytes - 8)).Contains
      (scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i.val + lane))) at inside
    rw [← BitVec.ofNat_add, ← Nat.add_assoc, ← eq] at inside
    exact Or.inr (Or.inr inside)

end Rlp.ARM64
