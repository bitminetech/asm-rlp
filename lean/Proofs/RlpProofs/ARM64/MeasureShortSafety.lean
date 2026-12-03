import RlpProofs.ARM64.MeasureShortTrace

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement Event SafeTrace StackAccess)
open Crypto.Baseline (Region Authority Preserves)

private def stacklessSafeEvent (call : Call) (p : Placement) (authority : Authority) (e : Event) : Prop :=
  e.pc ∈ e.fetched ∧
  (∀ a ∈ e.fetched, p.code.Contains a ∧ authority.executable a) ∧
  (∀ a ∈ e.reads, authority.readable a ∧ (call.inputReadable a ∨ call.headerReadable a)) ∧
  e.writes = [] ∧ e.sp = p.stack.base

private theorem stackless_trace_safe {call : Call} {p : Placement} {authority : Authority}
    {events : List Event} (zero : p.stack.bytes = 0)
    (good : ∀ e ∈ events, stacklessSafeEvent call p authority e) (written : List Addr) :
    SafeTrace call p authority written events := by
  induction events generalizing written with
  | nil => trivial
  | cons event rest ih =>
    obtain ⟨pc, fetch, reads, writes, stack⟩ := good event List.mem_cons_self
    refine ⟨pc, fetch, ?_, ?_, ?_, ih (fun e h => good e (List.mem_cons_of_mem _ h)) _⟩
    · intro a h
      obtain ⟨readable, base⟩ := reads a h
      exact ⟨readable, base.elim Or.inl (Or.inr ∘ Or.inl)⟩
    · simp [writes]
    · unfold StackAccess
      rw [stack, BitVec.sub_self, zero]
      refine ⟨by decide, ?_⟩
      intro a _ contained
      have empty : ¬p.stack.Contains a := by unfold Region.Contains; rw [zero, Nat.add_zero]; omega
      exact (empty contained).elim

private theorem short_events_safe
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state) :
    SafeTrace (.measure items data scratch itemsOffset dataOffset records bytes) p authority []
      (shortMeasureEvents p.code.base state.sp items.base data.base scratch.base) := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  have native : NativeEntry call p authority state := entry.2.2.2.2
  have zero : p.stack.bytes = 0 := entry.2.2.2.1
  have stack : state.sp = p.stack.base := by simpa [zero] using native.stackTop
  obtain ⟨itemsLayout, dataLayout, _, scratchLayout⟩ := entry.2.1
  obtain ⟨itemsSized, itemsLower, _, itemsExtent, _, _⟩ := itemsLayout.1
  obtain ⟨dataSized, dataLower, _, dataExtent, _, _⟩ := dataLayout.1
  have placed := entry.2.2.1
  obtain ⟨codeValid, _, _, _, _, _, executable, readable, _⟩ := placed
  have room {r : Region} {count : Nat} (valid : r.Valid) (len : count ≤ r.bytes) :
      (Region.mk r.base count).Valid := by
    unfold Region.Valid at valid ⊢
    change r.base.toNat + count ≤ 2 ^ 64
    omega
  have itemRead (off : Nat) (bound : off + 8 ≤ 24) :
      ∀ a ∈ measureByteRange (items.base + BitVec.ofNat 64 off) 8, call.inputReadable a := by
    intro a member
    obtain ⟨k, lane, rfl⟩ := List.mem_map.mp member
    have fits := List.mem_range.mp lane
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inl (.inl (caller_region_contains_offset (Region.mk items.base 24)
      (room itemsSized.1 (by omega)) (off + k) (by change off + k < 24; omega)))
  have dataRead : ∀ a ∈ measureByteRange (data.base + 8) 8, call.inputReadable a := by
    intro a member
    obtain ⟨k, lane, rfl⟩ := List.mem_map.mp member
    have fits := List.mem_range.mp lane
    change call.inputReadable (data.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 k)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inr (.inl (caller_region_contains_offset (Region.mk data.base 24)
      (room dataSized.1 (by omega)) (8 + k) (by change 8 + k < 24; omega)))
  have scratchRead : ∀ a ∈ measureByteRange scratch.base 8, call.headerReadable a := by
    intro a member
    obtain ⟨k, lane, rfl⟩ := List.mem_map.mp member
    exact caller_region_contains_offset (Region.mk scratch.base 8)
      (room scratchLayout.1 scratchLayout.2.2.1) _ (List.mem_range.mp lane)
  have one (offset : Nat) (bound : offset + 4 ≤ p.code.bytes) (reads : List Addr)
      (grant : ∀ a ∈ reads, call.inputReadable a ∨ call.headerReadable a) :
      stacklessSafeEvent call p authority (measureEvent (p.code.base + BitVec.ofNat 64 offset) state.sp reads) := by
    refine ⟨?_, ?_, ?_, rfl, stack⟩
    · change p.code.base + BitVec.ofNat 64 offset ∈ measureByteRange _ 4
      refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), ?_⟩
      simp
    · intro a member
      obtain ⟨k, lane, rfl⟩ := List.mem_map.mp member
      have fits := List.mem_range.mp lane
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset p.code codeValid (offset + k) (by omega)
      exact ⟨inside, executable _ inside⟩
    · intro a member
      have permitted := grant a member
      exact ⟨readable a (permitted.elim Or.inl (Or.inr ∘ Or.inl)), permitted⟩
  apply stackless_trace_safe zero _ []
  intro e member
  simp only [shortMeasureEvents, measureEntryEvents, measureReturnEvents, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one 0x240 (by rw [native.codeSize, imageBytes_eq]; decide) _ fun a h => .inl (itemRead 8 (by decide) a h)
  · exact one 0x244 (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)
  · exact one 0x248 (by rw [native.codeSize, imageBytes_eq]; decide) _ fun a h => .inl (itemRead 16 (by decide) a h)
  · exact one 0x24c (by rw [native.codeSize, imageBytes_eq]; decide) _ fun a h => .inl (dataRead a h)
  · exact one 0x250 (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)
  · exact one 0x254 (by rw [native.codeSize, imageBytes_eq]; decide) _ fun a h => .inr (scratchRead a h)
  · exact one 0x258 (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)
  · exact one 0x25c (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)
  · exact one 0x260 (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)
  · exact one 0x264 (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)
  · exact one 0x338 (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)
  · exact one 0x33c (by rw [native.codeSize, imageBytes_eq]; decide) _ (by simp)

/-- The actual short-scratch run obeys the baseline event grants under any
schedule preserving the borrowed footprint. -/
theorem measure_short_safe
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state final : Arm64.State} {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    {trace : List Event}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state)
    (short : scratch.bytes < scratchSize records.size)
    (keeps : Preserves (p.footprint (.measure items data scratch itemsOffset dataOffset records bytes)) external)
    (run : target.run p authority external (Call.measure items data scratch itemsOffset dataOffset records bytes).instructionBound
      state = some (final, trace)) :
    SafeTrace (.measure items data scratch itemsOffset dataOffset records bytes) p authority [] trace := by
  obtain ⟨out, events, scheduled, _, _, _, _, _, canonical, _⟩ := measure_short_scheduled entry short keeps
  have same : trace = events := congrArg Prod.snd (Option.some.inj (run.symm.trans scheduled))
  rw [same, canonical]
  exact short_events_safe entry

private def shortOffsets : List Nat :=
  [0x240, 0x244, 0x248, 0x24c, 0x250, 0x254, 0x258, 0x25c, 0x260, 0x264, 0x338, 0x33c]

private theorem short_event_offset {base sp items data scratch : Addr} {event : Event}
    (member : event ∈ shortMeasureEvents base sp items data scratch) :
    ∃ off ∈ shortOffsets, event.pc = base + BitVec.ofNat 64 off := by
  simp only [shortMeasureEvents, measureEntryEvents, measureReturnEvents, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x240, by decide, rfl⟩
  · exact ⟨0x244, by decide, rfl⟩
  · exact ⟨0x248, by decide, rfl⟩
  · exact ⟨0x24c, by decide, rfl⟩
  · exact ⟨0x250, by decide, rfl⟩
  · exact ⟨0x254, by decide, rfl⟩
  · exact ⟨0x258, by decide, rfl⟩
  · exact ⟨0x25c, by decide, rfl⟩
  · exact ⟨0x260, by decide, rfl⟩
  · exact ⟨0x264, by decide, rfl⟩
  · exact ⟨0x338, by decide, rfl⟩
  · exact ⟨0x33c, by decide, rfl⟩

set_option maxRecDepth 16384 in
private theorem short_offset_instructions {off : Nat} (inside : off ∈ shortOffsets) :
    let inst := (imageInstruction off).getD .nop
    imageInstruction off = some inst ∧ instructionClass inst = true := by
  simp only [shortOffsets, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
/-- The insufficient-scratch branch meets the complete per-execution
baseline guarantees, including its timing classification and disclosures. -/
theorem measure_short_execution
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State} {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state)
    (short : scratch.bytes < scratchSize records.size)
    (keeps : Preserves (p.footprint (.measure items data scratch itemsOffset dataOffset records bytes)) external) :
    let call := Call.measure items data scratch itemsOffset dataOffset records bytes
    ∃ final trace, target.run p authority external call.instructionBound state = some (final, trace) ∧
      returned p state final ∧ call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
      trace.length ≤ call.instructionBound ∧ SafeTrace call p authority [] trace ∧
      callsAndEffects .measure state trace ∧ timing state trace ∧ disclosures call state final trace ∧
      (∀ region ∈ call.inputs, ∀ addr, region.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      (∀ addr, p.code.Contains addr → final.mem.read8 addr = state.mem.read8 addr) := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨final, trace, run, len, noWrites, ret, result, preserved, canonical, _⟩ :=
    measure_short_scheduled entry short keeps
  have budget : trace.length ≤ call.instructionBound := by
    rw [len]
    change 12 ≤ 2048 * (1 + records.size)
    omega
  refine ⟨final, trace, run, ret, result, budget, measure_short_safe entry short keeps run,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro event member
    rw [canonical] at member
    obtain ⟨off, lies, pc⟩ := short_event_offset member
    have bound : 0x240 ≤ off ∧ off < 0x348 := by simp [shortOffsets] at lies; omega
    have hasBase : state.pc - BitVec.ofNat 64 0x240 = p.code.base := by
      have start : state.pc = p.code.base + BitVec.ofNat 64 0x240 := native.pc
      rw [start, BitVec.add_sub_cancel]
    change (0x240 ≤ (event.pc - (state.pc - BitVec.ofNat 64 0x240)).toNat ∧
      (event.pc - (state.pc - BitVec.ofNat 64 0x240)).toNat < 0x348) ∨ _
    rw [hasBase, pc, BitVec.add_comm p.code.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2^64)]
    exact Or.inl bound
  · intro event member
    rw [canonical] at member
    obtain ⟨off, lies, pc⟩ := short_event_offset member
    have bound : off < 2^64 := by simp [shortOffsets] at lies; omega
    obtain ⟨decoded, allowed⟩ := short_offset_instructions lies
    have fetched := fetch_loaded (state := state.setPC event.pc) bound decoded
      (by exact pc) (by exact native.loaded)
    change (program p.code.base).fetchMem state.mem event.pc =
      some ((imageInstruction off).getD .nop) at fetched
    simp only [Arm64.Program.fetchMem, program_no_hooks, Option.isSome_none, Bool.false_eq_true,
      if_false] at fetched
    by_cases aligned : event.pc.toNat % 4 = 0
    · rw [if_neg (not_not_intro aligned)] at fetched
      by_cases ready : state.mem.canExec event.pc 4 = true
      · exact ⟨_, by simpa [ready] using fetched, allowed⟩
      · simp [Bool.eq_false_of_not_eq_true ready] at fetched
    · rw [if_pos aligned] at fetched
      exact (Option.some_ne_none _ fetched.symm).elim
  · refine ⟨result, ret.2.2.2.1, ret.2.2.2.2, ?_, ?_⟩
    · intro event member addr write _
      rw [noWrites event member] at write
      exact (List.not_mem_nil write).elim
    · intro event member addr write
      rw [noWrites event member] at write
      exact (List.not_mem_nil write).elim
  · intro region member addr inside
    exact preserved addr ⟨region, by simp [member], inside⟩
  · intro addr inside
    exact preserved addr ⟨p.code, by simp, inside⟩

end Rlp.ARM64
