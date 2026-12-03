import RlpProofs.X86_64.ScheduledTransfer
import RlpProofs.X86_64.MeasureOverflowEntry
import RlpProofs.LayoutTransport

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

/-- The linked measure routine returns its reference result under every
schedule preserving its borrowed locations. -/
theorem measure_scheduled
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {state : Cpu}
    {external : Nat → Memory → Memory}
    (entry : Entry target .measure
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    (preserves : Preserves
      (place.footprint (.measure items data scratch itemOffset dataOffset records bytes)) external) :
    let call := Call.measure items data scratch itemOffset dataOffset records bytes
    ∃ out trace, target.run place authority external call.instructionBound state = some (out, trace) ∧
      call.resultAt (target.memory out) (target.status out) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
      trace.length ≤ call.instructionBound ∧
      (∀ address, place.footprint call address → ¬ scratch.Contains address →
        out.mem.read address = state.mem.read address) ∧
      MeasuredSuffix out.mem scratch (lengths records bytes) (measureCallCutoff records bytes scratch.bytes) ∧
      (∀ address, place.footprint call address →
        ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
          records.size address → out.mem.read address = state.mem.read address) ∧
      (∃ raw, raw.map Event.public = trace ∧ TraceInitialized (entryReadable call place) (fun _ => False) raw ∧
        traceShape raw = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
          itemOffset dataOffset scratch.bytes records bytes) := by
  let call := Call.measure items data scratch itemOffset dataOffset records bytes
  let narrow := restrictAuthority authority (place.footprint call)
  have restricted : Entry target .measure call place narrow state := entry_restrict entry
  have serial : ∃ out trace, target.run place narrow (fun _ m => m) call.instructionBound state =
    some (out, trace) ∧ call.resultAt (target.memory out) (target.status out) ∧
    out.rip = place.returnAddress ∧ out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
    trace.length ≤ call.instructionBound ∧
    (∀ address, ¬ scratch.Contains address → out.mem.read address = state.mem.read address) ∧
    MeasuredSuffix out.mem scratch (lengths records bytes) (measureCallCutoff records bytes scratch.bytes) ∧
    (∀ address, ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
      records.size address → out.mem.read address = state.mem.read address) ∧
    (∃ raw, raw.map Event.public = trace ∧ TraceInitialized (entryReadable call place) (fun _ => False) raw ∧
        traceShape raw = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
          itemOffset dataOffset scratch.bytes records bytes) := by
    by_cases insufficient : scratch.bytes < scratchSize records.size
    · obtain ⟨out, trace, run, result, rip, rsp, mem, live, length, rawProof⟩ :=
        measure_insufficient_target restricted insufficient
      refine ⟨out, trace, run, result, rip, rsp, live, ?_, (fun _ _ => by rw [mem]), ?_,
        (fun _ _ => by rw [mem]), rawProof⟩
      · change trace.length ≤ 2048 * (1 + records.size)
        omega
      · intro i start
        rw [measureCallCutoff, if_pos insufficient] at start
        have bound : i.val < records.size := by simpa only [lengths_size] using i.isLt
        omega
    · by_cases fits : subtreeLength records bytes 0 < wordLimit
      · exact measure_success_entry restricted (by omega) fits
      · exact measure_overflow_entry restricted (by omega) (Nat.le_of_not_gt fits)
  obtain ⟨out, trace, run, result, rip, rsp, live, length, unchanged, suffix, exactFrame, rawProof⟩ := serial
  obtain ⟨actual, scheduled, agree⟩ := scheduled_transfer preserves run
  have statusEq : target.status actual = target.status out :=
    (congrArg status agree.1).symm
  have ripEq : out.rip = actual.rip := by
    simpa only [coreState] using (congrArg Cpu.rip agree.1)
  have regsEq : out.regs = actual.regs := by
    simpa only [coreState] using (congrArg Cpu.regs agree.1)
  have liveEq : out.ms = actual.ms := by
    simpa only [coreState] using (congrArg Cpu.ms agree.1)
  refine ⟨actual, trace, scheduled, ?_, ripEq.symm.trans rip, ?_, liveEq.symm.trans live, length, ?_, ?_, ?_, rawProof⟩
  · rw [statusEq]
    exact call.resultAt_transport entry.2.1 result fun r member addr inside =>
      agree.2 addr ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr member))), inside⟩
  · rw [← regsEq, rsp]
  · intro address borrowed outside
    exact (agree.2 address borrowed).symm.trans (unchanged address outside)
  · intro i written
    obtain ⟨fits, lanes⟩ := suffix i written
    refine ⟨fits, fun lane => ?_⟩
    have inside : scratch.Contains (scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane.val)) := by
      have short : ¬ scratch.bytes < scratchSize records.size := by
        intro insufficient
        rw [measureCallCutoff, if_pos insufficient] at written
        have bound : i.val < records.size := by simpa only [lengths_size] using i.isLt
        omega
      have sized : Sized state.mem.read scratch := entry.2.1.2.2.2
      apply writtenSlot_inside sized (Nat.le_of_not_gt short)
      exact ⟨i.val, written, by simpa only [lengths_size] using i.isLt, lane.val, lane.isLt, rfl⟩
    exact (agree.2 _ ⟨scratch, by simp [call, Call.mutableRegions], inside⟩).symm.trans (lanes lane)
  · intro address borrowed outside
    exact (agree.2 address borrowed).symm.trans (exactFrame address outside)

/-- A fitting measurement or capacity refusal gives the same reference result
under every schedule preserving its borrowed locations. -/
theorem measure_scheduled_fitting_or_insufficient
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {state : Cpu}
    {external : Nat → Memory → Memory}
    (entry : Entry target .measure
      (.measure items data scratch itemOffset dataOffset records bytes) place authority state)
    (preserves : Preserves
      (place.footprint (.measure items data scratch itemOffset dataOffset records bytes)) external)
    (_noOverflow : scratch.bytes < scratchSize records.size ∨
      subtreeLength records bytes 0 < wordLimit) :
    let call := Call.measure items data scratch itemOffset dataOffset records bytes
    ∃ out trace, target.run place authority external call.instructionBound state = some (out, trace) ∧
      call.resultAt (target.memory out) (target.status out) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
      trace.length ≤ call.instructionBound ∧
      (∀ address, place.footprint call address → ¬ scratch.Contains address →
        out.mem.read address = state.mem.read address) :=
  by
    obtain ⟨out, trace, run, result, rip, rsp, live, length, outside, _⟩ :=
      measure_scheduled entry preserves
    exact ⟨out, trace, run, result, rip, rsp, live, length, outside⟩

end Rlp.X86_64
