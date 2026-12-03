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
        out.mem.read address = state.mem.read address) := by
  let call := Call.measure items data scratch itemOffset dataOffset records bytes
  let narrow := restrictAuthority authority (place.footprint call)
  have restricted : Entry target .measure call place narrow state := entry_restrict entry
  have serial : ∃ out trace, target.run place narrow (fun _ m => m) call.instructionBound state =
    some (out, trace) ∧ call.resultAt (target.memory out) (target.status out) ∧
    out.rip = place.returnAddress ∧ out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.ms = none ∧
    trace.length ≤ call.instructionBound ∧
    (∀ address, ¬ scratch.Contains address → out.mem.read address = state.mem.read address) := by
    by_cases insufficient : scratch.bytes < scratchSize records.size
    · obtain ⟨out, trace, run, result, rip, rsp, mem, live, length⟩ :=
        measure_insufficient_target restricted insufficient
      refine ⟨out, trace, run, result, rip, rsp, live, ?_, fun _ _ => by rw [mem]⟩
      change trace.length ≤ 2048 * (1 + records.size)
      omega
    · by_cases fits : subtreeLength records bytes 0 < wordLimit
      · exact measure_success_entry restricted (by omega) fits
      · exact measure_overflow_entry restricted (by omega) (Nat.le_of_not_gt fits)
  obtain ⟨out, trace, run, result, rip, rsp, live, length, unchanged⟩ := serial
  obtain ⟨actual, scheduled, agree⟩ := scheduled_transfer preserves run
  have statusEq : target.status actual = target.status out :=
    (congrArg status agree.1).symm
  have ripEq : out.rip = actual.rip := by
    simpa only [coreState] using (congrArg Cpu.rip agree.1)
  have regsEq : out.regs = actual.regs := by
    simpa only [coreState] using (congrArg Cpu.regs agree.1)
  have liveEq : out.ms = actual.ms := by
    simpa only [coreState] using (congrArg Cpu.ms agree.1)
  refine ⟨actual, trace, scheduled, ?_, ripEq.symm.trans rip, ?_, liveEq.symm.trans live, length, ?_⟩
  · rw [statusEq]
    exact call.resultAt_transport entry.2.1 result fun r member addr inside =>
      agree.2 addr ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr member))), inside⟩
  · rw [← regsEq, rsp]
  · intro address borrowed outside
    exact (agree.2 address borrowed).symm.trans (unchanged address outside)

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
  measure_scheduled entry preserves

end Rlp.X86_64
