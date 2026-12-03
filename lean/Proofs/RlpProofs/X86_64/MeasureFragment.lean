import RlpProofs.X86_64.MeasureOverflowEntry
import RlpProofs.X86_64.MeasureSites

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference

/-- The loop-based budget leaves room for a wrapper's own instructions
within the public call budget. -/
def measureFragmentBudget (records : Array Record) : Nat :=
  measureReverseBudget records records.size + 9

def MeasureEventSite (base : Val) (event : Event) : Prop :=
  ∃ site form, site ∈ Routine.measure.sites ∧ event.pc = base + BitVec.ofNat 64 site.offset ∧
    siteAt site.offset = some site ∧ decodeForm site.bytes 0 = some (form, site.length) ∧
    Routine.measure.validEdge site form = true ∧
    event.public.fetched = (Access.mk .fetch event.pc site.length).addresses ∧ event.pc ∈ event.public.fetched ∧
    (timingClass form = .publicLength → site.offset ∈ publicLengthSites)

private theorem refusal_trace_initialized {call : Call} {place : Rlp.Baseline.Placement}
    {authority : Authority} {trace : List Event}
    (granted : ∀ e ∈ trace, e.accesses.all (permits (refusalAuthority place call authority)) = true) :
    TraceInitialized (entryReadable call place) (fun _ => False) trace := by
  apply traceInitialized_of_reads
  intro a reads
  obtain ⟨e, observed, lane⟩ := List.mem_flatMap.mp reads
  change a ∈ (e.accesses.filter (fun access => decide (access.kind = .read))).flatMap Access.addresses at lane
  obtain ⟨access, member, byte⟩ := List.mem_flatMap.mp lane
  obtain ⟨issued, read⟩ := List.mem_filter.mp member
  have resource := permit_byte (List.all_eq_true.mp (granted e observed) access issued) a byte
  rw [decide_eq_true_eq.mp read] at resource
  exact .inl resource.2

/-- One real measure call, with a caller-supplied saved link that may be a
linked continuation, runs from entry through its matching RET. -/
theorem measure_fragment
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : MeasureCoreEntry
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state) :
    let call := Call.measure items data scratch itemOffset dataOffset records bytes
    ∃ out trace,
      runUntilReturn place.code.base (permits authority) sequential (measureFragmentBudget records)
        0 0 state = some (out, trace) ∧
      call.resultAt (memory out) (status out) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
      out.flags.df = state.flags.df ∧
      (∀ r ∈ calleeSaved, out.regs.get r = state.regs.get r) ∧
      (∀ addr, ¬ scratch.Contains addr → out.mem.read addr = state.mem.read addr) ∧
      trace.length ≤ measureFragmentBudget records ∧
      traceShape trace = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
        itemOffset dataOffset scratch.bytes records bytes ∧
      (∀ event ∈ trace, event.sp = state.regs.get .rsp) ∧
      MeasuredSuffix out.mem scratch (lengths records bytes) (measureCallCutoff records bytes scratch.bytes) ∧
      (∀ address, ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
        records.size address → out.mem.read address = state.mem.read address) ∧
      TraceInitialized (entryReadable call place) (fun _ => False) trace ∧
      (∀ event ∈ trace, MeasureEventSite place.code.base event) := by
  let call := Call.measure items data scratch itemOffset dataOffset records bytes
  have primitive : ∃ out trace,
      runUntilReturn place.code.base (permits authority) sequential (measureFragmentBudget records)
        0 0 state = some (out, trace) ∧
      call.resultAt (memory out) (status out) ∧ out.rip = place.returnAddress ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
      (∀ addr, ¬ scratch.Contains addr → out.mem.read addr = state.mem.read addr) ∧
      trace.length ≤ measureFragmentBudget records ∧
      traceShape trace = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
        itemOffset dataOffset scratch.bytes records bytes ∧
      MeasuredSuffix out.mem scratch (lengths records bytes) (measureCallCutoff records bytes scratch.bytes) ∧
      (∀ address, ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
        records.size address → out.mem.read address = state.mem.read address) ∧
      TraceInitialized (entryReadable call place) (fun _ => False) trace := by
    by_cases short : scratch.bytes < scratchSize records.size
    · obtain ⟨out, trace, run, result, sp, rip, mem, live, len, permissions, shape⟩ :=
        measure_insufficient_core entry short
      have enough : 10 ≤ measureFragmentBudget records := by
        unfold measureFragmentBudget measureReverseBudget
        omega
      have padded := runUntilReturn_moreFuel place.code.base (permits authority) sequential
        run (measureFragmentBudget records - 10)
      rw [show 10 + (measureFragmentBudget records - 10) = measureFragmentBudget records by omega] at padded
      refine ⟨out, trace, padded, result, rip, sp, live, (fun _ _ => by rw [mem]), by omega, shape,
        ?_, (fun _ _ => by rw [mem]), refusal_trace_initialized permissions⟩
      intro i lower
      rw [measureCallCutoff, if_pos short] at lower
      have bound : i.val < records.size := Nat.lt_of_lt_of_eq i.isLt (lengths_size records bytes)
      omega
    · by_cases fits : subtreeLength records bytes 0 < wordLimit
      · obtain ⟨out, _, _, result, rip, sp, live, _, frame, suffix, written, raw, _, init, shape, run, len⟩ :=
          measure_success_core entry (by omega) fits
        exact ⟨out, raw, run, result, rip, sp, live, frame, len, shape, suffix, written, init⟩
      · obtain ⟨out, _, _, result, rip, sp, live, _, frame, suffix, written, raw, _, init, shape, run, len⟩ :=
          measure_overflow_core entry (by omega) (Nat.le_of_not_gt fits)
        exact ⟨out, raw, run, result, rip, sp, live, frame, len, shape, suffix, written, init⟩
  obtain ⟨out, trace, run, result, rip, sp, live, frame, len, shape, suffix, written, init⟩ := primitive
  have entryIP : state.rip = place.code.base + BitVec.ofNat 64 0x280 := entry.native.pc
  have starts : (state.rip - place.code.base).toNat ∈ Routine.measure.sites.map Site.offset := by
    rw [entryIP, BitVec.add_comm place.code.base, BitVec.add_sub_cancel]
    decide +kernel
  obtain ⟨direction, saved, checked⟩ := measure_run_sites starts run
  refine ⟨out, trace, run, result, rip, sp, live, direction, saved, frame, len, shape, ?_, suffix, written, init, ?_⟩
  · intro event member
    obtain ⟨_, _, _, _, _, _, _, sp, _, _, _⟩ := checked event member
    exact sp
  · intro event member
    obtain ⟨site, form, appears, found, decoded, edge, atPC, _, fetched, first, timing⟩ := checked event member
    exact ⟨site, form, appears, atPC, found, decoded, edge, fetched, first, timing⟩

end Rlp.X86_64
