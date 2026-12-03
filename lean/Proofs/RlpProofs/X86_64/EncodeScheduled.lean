import RlpProofs.X86_64.EncodeSerial
import RlpProofs.X86_64.ScheduledTransfer

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem encode_call_cases {c : Call} (kind : function c = .encode) :
    ∃ items data scratch output itemOffset dataOffset records bytes,
      c = .encode items data scratch output itemOffset dataOffset records bytes := by
  cases c <;> simp [function] at kind
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- Functional correctness, ABI and isolation for every allowed interleaving of
the linked x86-64 encoder. -/
theorem encode_scheduled
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    {external : Nat → Memory → Memory}
    (entry : Entry target .encode call place authority before)
    (allowed : Preserves (place.footprint call) external) :
    ∃ final trace serial, target.run place authority external call.instructionBound before = some (final, trace) ∧
      CpuAgrees (place.footprint call) serial final ∧
      target.returned place before final ∧ call.resultAt (memory final) (status final) ∧
      (∀ region ∈ call.inputs, ∀ address, region.Contains address → memory final address = memory before address) ∧
      (∀ address, place.code.Contains address → memory final address = memory before address) ∧
      trace.length ≤ call.instructionBound ∧
      target.callsAndEffects .encode before trace ∧ target.timing before trace ∧
      (match call with
        | .encode items data scratch output iOff dOff records bytes =>
          trace = (encodeLinkedTrace place.code place.stack output items.base data.base scratch.base
            iOff dOff scratch.bytes records bytes).map Event.public
        | _ => False) ∧
      (match call with
        | .encode _ _ scratch output _ _ records bytes =>
          EncodeWriteEffects place before serial scratch output records bytes
        | _ => False) := by
  obtain ⟨items, data, scratch, output, iOff, dOff, records, bytes, rfl⟩ := encode_call_cases entry.1
  let call := Call.encode items data scratch output iOff dOff records bytes
  let localAuthority := restrictAuthority authority (place.footprint call)
  obtain ⟨serial, raw, run, abi, value, frame, effects, sites, traceShape, _⟩ := encode_serial (entry_restrict entry)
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
    refine same.symm.trans (frame addr ?_ ?_ ?_)
    · exact fun overlap => sep.2 place.stack (by simp) r member addr ⟨overlap, inside⟩
    · exact fun overlap => sep.2 scratch (by simp [Call.mutableRegions]) r member addr ⟨overlap, inside⟩
    · exact fun overlap => sep.2 output (by simp [Call.mutableRegions]) r member addr ⟨overlap, inside⟩
  have origin : before.rip = place.code.base + BitVec.ofNat 64 Routine.encode.offset := entry.2.2.2.2.pc
  obtain ⟨effect, timing⟩ := encoder_effects_timing_of_sites origin entry.2.2.2.2.loaded sites
  refine ⟨final, raw.map Event.public, serial, actual, agree, ?_, ?_, ?_, ?_, ?_, effect, timing, congrArg (List.map Event.public) traceShape, effects⟩
  · exact ⟨(congrArg Cpu.rip agree.1).symm.trans abi.1,
      (congrArg (Regs.get · .rsp) registers).symm.trans abi.2.1,
      (fun r member => (congrArg (Regs.get · r) registers).symm.trans (abi.2.2.1 r member)),
      (congrArg (fun state : Cpu => state.flags.df) agree.1).symm.trans abi.2.2.2.1,
      (congrArg Cpu.ms agree.1).symm.trans abi.2.2.2.2⟩
  · rw [← statusEq]
    apply Call.resultAt_transport entry.2.1 value
    intro region member address inside
    have localMember : region ∈ call.mutableRegions := member
    exact agree.2 address ⟨region, by simp [localMember], inside⟩
  · exact fun r member => preserves r (List.mem_cons_of_mem _ member)
  · exact preserves place.code (by simp)
  · rw [List.length_map]
    exact runUntilReturn_length run

theorem encode_frame_field :
    ∀ c p a s, Entry target .encode c p a s →
    ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ address, ¬ p.stack.Contains address → (∀ w ∈ c.mutableRegions, ¬ w.Contains address) →
      memory final address = memory s address := by
  intro c p a s entry final trace actual address noStack noWrite
  obtain ⟨items, data, scratch, output, io, doff, records, bytes, rfl⟩ := encode_call_cases entry.1
  obtain ⟨native, raw, run, _, _, frame, _, _, _, _⟩ := encode_serial entry
  change scheduledRun p a (fun _ m => m) _ s = _ at actual
  rw [scheduledRun_idle, run] at actual
  have same : native = final := congrArg Prod.fst (Option.some.inj actual)
  subst final
  exact frame address noStack (noWrite scratch (by simp [Call.mutableRegions]))
    (noWrite output (by simp [Call.mutableRegions]))

end Rlp.X86_64
