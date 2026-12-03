import RlpProofs.X86_64.DecodeSites
import RlpProofs.X86_64.MeasureTraceScope
import RlpProofs.X86_64.EncodeSizeStackTrace
import RlpProofs.X86_64.ScheduledTransfer
import RlpProofs.LayoutTransport

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

theorem decode_safe_trace {call : Call} {p : Placement} {a : Authority} {before out : Cpu}
    {raw : List Event} {fuel : Nat}
    (entry : Entry target .decode call p a before)
    (serial : runUntilReturn p.code.base (permits (scopedAuthority p call a)) sequential fuel 0 0 before =
      some (out, raw))
    (initialized : InitializedReads call p [] (raw.map Event.public))
    (stack : StackTrace p.stack (raw.map Event.public)) :
    SafeTrace call p a [] (raw.map Event.public) := by
  have pc : before.rip = p.code.base := by
    have native := entry.2.2.2.2.pc
    rw [entry.1] at native
    simpa [routine, Routine.offset] using native
  have starts : (before.rip - p.code.base).toNat ∈ decoderStarts := by
    rw [pc, BitVec.sub_self]
    decide +kernel
  have sites := decoder_run_sites starts serial
  have grants := fun event member => runUntilReturn_permits serial event member
  clear serial starts pc entry
  generalize hw : ([] : List Val) = previous at initialized ⊢
  clear hw
  induction raw generalizing previous with
  | nil => trivial
  | cons event raw ih =>
    have site := (sites event List.mem_cons_self).atSite
    obtain ⟨_, _, _, _, _, _, _, _, _, _, first, _⟩ := site
    obtain ⟨available, later⟩ := initialized
    have localGrants := grants event List.mem_cons_self
    refine ⟨first, (fun addr h => event_fetch_scope localGrants h), ?_,
      (fun addr h => event_write_scope localGrants h), stack.1, ?_⟩
    · intro addr read
      exact ⟨(event_read_scope localGrants read).1, available addr read⟩
    · exact ih stack.2 (fun ev h => sites ev (.tail _ h)) (fun ev h => grants ev (.tail _ h)) _ later

/-- Move the checked decoder's native return and result to the actual machine
obtained by replaying under an arbitrary preserving scheduler. -/
theorem decode_schedule_run {call : Call} {p : Placement} {a : Authority} {before serial : Cpu}
    {external : Nat → Memory → Memory} {raw : List Event}
    (entry : Entry target .decode call p a before)
    (serialRun : runUntilReturn p.code.base (permits (restrictAuthority a (p.footprint call)))
      sequential call.instructionBound 0 0 before = some (serial, raw))
    (abi : returned p before serial) (result : call.resultAt (memory serial) (status serial))
    (keep : Preserves (p.footprint call) external) :
    ∃ final, target.run p a external call.instructionBound before = some (final, raw.map Event.public) ∧
      CpuAgrees (p.footprint call) serial final ∧
      returned p before final ∧ call.resultAt (memory final) (status final) := by
  have idle : target.run p (restrictAuthority a (p.footprint call)) (fun _ m => m)
      call.instructionBound before = some (serial, raw.map Event.public) := by
    change scheduledRun p _ (fun _ m => m) _ _ = _
    rw [scheduledRun_idle, serialRun]
    rfl
  obtain ⟨out, actual, same⟩ := scheduled_transfer (p := p) (c := call) keep idle
  have registers := congrArg Cpu.regs same.1
  have codeEq : status serial = status out := congrArg (fun regs : Regs => (regs.get .rax).toNat) registers
  refine ⟨out, actual, same, ?_, ?_⟩
  · exact ⟨(congrArg Cpu.rip same.1).symm.trans abi.1,
      (congrArg (Regs.get · .rsp) registers).symm.trans abi.2.1,
      fun r member => (congrArg (Regs.get · r) registers).symm.trans (abi.2.2.1 r member),
      (congrArg (fun s : Cpu => s.flags.df) same.1).symm.trans abi.2.2.2.1,
      (congrArg Cpu.ms same.1).symm.trans abi.2.2.2.2⟩
  · rw [← codeEq]
    apply Call.resultAt_transport entry.2.1 result
    intro region member address inside
    exact same.2 address ⟨region, by simp [member], inside⟩

end Rlp.X86_64
