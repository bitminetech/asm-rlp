import RlpProofs.X86_64.EncodeSizeSerial
import RlpProofs.X86_64.ScheduledTransfer
import RlpProofs.LayoutTransport

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem encode_size_call_cases {c : Call} (kind : function c = .encodeSize) :
    ∃ items data scratch output itemOffset dataOffset records bytes,
      c = .encodeSize items data scratch output itemOffset dataOffset records bytes := by
  cases c <;> simp [function] at kind
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- The successful first-return result and ABI transfer from the linked
serial run to each schedule preserving the borrowed footprint. -/
theorem encode_size_scheduled
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu} {external : Nat → Memory → Memory}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before)
    (allowed : Preserves (place.footprint
      (.encodeSize items data scratch output itemOffset dataOffset records bytes)) external) :
    let call := Call.encodeSize items data scratch output itemOffset dataOffset records bytes
    ∃ final trace serial,
      target.run place authority external call.instructionBound before = some (final, trace) ∧
      EncodeSizeExit call place before serial scratch output records bytes ∧
      CpuAgrees (place.footprint call) serial final ∧
      target.returned place before final ∧ call.resultAt (memory final) (status final) ∧
      (∀ region ∈ call.inputs, ∀ address, region.Contains address →
        memory final address = memory before address) ∧
      (∀ address, place.code.Contains address → memory final address = memory before address) ∧
      trace.length ≤ call.instructionBound ∧
      trace = (encodeSizeTrace place.code.base (before.regs.get .rsp) items.base data.base scratch.base
        output.base itemOffset dataOffset scratch.bytes records bytes).map Event.public ∧
      ∃ raw, trace = raw.map Event.public ∧ EncodeSizeTraceFacts call place raw := by
  let call := Call.encodeSize items data scratch output itemOffset dataOffset records bytes
  let localAuthority := restrictAuthority authority (place.footprint call)
  obtain ⟨serial, raw, run, fields, traceEq, facts⟩ := encode_size_serial (entry_restrict entry)
  have idle : target.run place localAuthority (fun _ m => m)
      call.instructionBound before = some (serial, raw.map Event.public) := by
    change scheduledRun place localAuthority (fun _ m => m) call.instructionBound before = _
    rw [scheduledRun_idle, run]
    rfl
  obtain ⟨final, actual, agree⟩ := scheduled_transfer (p := place) (c := call) allowed idle
  have registers : serial.regs = final.regs := by
    have eq := congrArg Cpu.regs agree.1
    exact eq
  have statusEq : status serial = status final :=
    congrArg (fun regs : Regs => (regs.get .rax).toNat) registers
  have preserves (r : Region) (member : r ∈ place.code :: call.inputs) (addr : Val)
      (inside : r.Contains addr) : memory final addr = memory before addr := by
    have sep := entry.2.2.1.2.2.2.2.2.1
    change final.mem.read addr = before.mem.read addr
    have same := agree.2 addr (by
      rcases List.mem_cons.mp member with pc | data
      · exact ⟨r, by simp [pc], inside⟩
      · exact ⟨r, by simp [data], inside⟩)
    refine same.symm.trans (fields.frame addr ?_ ?_ ?_)
    · exact fun overlap => sep.2 place.stack (by simp) r member addr ⟨overlap, inside⟩
    · exact fun overlap => sep.2 scratch (by simp [Call.mutableRegions]) r member addr ⟨overlap, inside⟩
    · exact fun overlap => sep.2 output (by simp [Call.mutableRegions]) r member addr ⟨overlap, inside⟩
  refine ⟨final, raw.map Event.public, serial, actual, fields, agree, ?_, ?_, ?_, ?_, ?_, ?_, ⟨raw, rfl, facts⟩⟩
  · exact ⟨(congrArg Cpu.rip agree.1).symm.trans fields.rip,
      (congrArg (Regs.get · .rsp) registers).symm.trans fields.rsp,
      (fun r member => (congrArg (Regs.get · r) registers).symm.trans (fields.abi r member)),
      (congrArg (fun state : Cpu => state.flags.df) agree.1).symm.trans
        (fields.df.trans entry.2.2.2.2.df),
      (congrArg Cpu.ms agree.1).symm.trans fields.live⟩
  · rw [← statusEq]
    apply Call.resultAt_transport entry.2.1 fields.result
    intro region member address inside
    have localMember : region ∈ call.mutableRegions := member
    exact agree.2 address ⟨region, by simp [localMember], inside⟩
  · exact fun r member => preserves r (List.mem_cons_of_mem _ member)
  · exact preserves place.code (by simp)
  · rw [List.length_map]
    exact runUntilReturn_length run
  · exact congrArg (List.map Event.public) traceEq

theorem encode_size_frame_field :
    ∀ c p a s, Entry target .encodeSize c p a s →
    ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ address, ¬ p.stack.Contains address → (∀ w ∈ c.mutableRegions, ¬ w.Contains address) →
      memory final address = memory s address := by
  intro c p a s entry final trace actual address noStack noWrite
  obtain ⟨items, data, scratch, output, io, doff, records, bytes, rfl⟩ := encode_size_call_cases entry.1
  obtain ⟨native, raw, run, fields, _, _⟩ := encode_size_serial entry
  change scheduledRun p a (fun _ m => m) _ s = _ at actual
  rw [scheduledRun_idle, run] at actual
  have same : native = final := congrArg Prod.fst (Option.some.inj actual)
  subst final
  exact fields.frame address noStack (noWrite scratch (by simp [Call.mutableRegions]))
    (noWrite output (by simp [Call.mutableRegions]))

end Rlp.X86_64
