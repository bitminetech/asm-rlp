import RlpProofs.X86_64.Schedule
import RlpProofs.X86_64.Target
import RlpProofs.ReadableFootprint

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

/-- Limiting permission checks to the entry's borrowed regions keeps the entry valid. -/
theorem entry_restrict {f : Function} {c : Call} {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target f c p a s) :
    Entry target f c p (restrictAuthority a (p.footprint c)) s := by
  obtain ⟨kind, valid, place, stack, native⟩ := entry
  obtain ⟨code, frame, link, outside, linkInside, separate, exec, read, write⟩ := place
  refine ⟨kind, valid, ⟨code, frame, link, outside, linkInside, separate, ?_, ?_, ?_⟩, stack, native⟩
  · intro address inside
    exact ⟨exec address inside, ⟨p.code, by simp, inside⟩⟩
  · intro address access
    refine ⟨read address access, ?_⟩
    rcases access with input | header | frame
    · exact p.readable_footprint valid (.inl input)
    · exact p.readable_footprint valid (.inr header)
    · exact ⟨p.stack, by simp, frame⟩
  · intro address access
    have allowed := write address access
    have footprint : p.footprint c address := by
      rcases access with frame | ⟨region, member, inside⟩
      · exact ⟨p.stack, by simp, frame⟩
      · exact ⟨region, by simp [member], inside⟩
    exact ⟨⟨allowed.1, footprint⟩, ⟨allowed.2, footprint⟩⟩

/-- Replay a completed borrowed serial run under any schedule preserving those
regions. Permission checks may then use the original entry authority. -/
theorem scheduled_transfer {p : Placement} {c : Call} {a : Authority} {s out : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (preserves : Preserves (p.footprint c) external)
    (idle : target.run p (restrictAuthority a (p.footprint c)) (fun _ m => m)
      c.instructionBound s = some (out, trace)) :
    ∃ actual, target.run p a external c.instructionBound s = some (actual, trace) ∧
      CpuAgrees (p.footprint c) out actual := by
  let source := permits (restrictAuthority a (p.footprint c))
  change scheduledRun p (restrictAuthority a (p.footprint c)) (fun _ m => m)
    c.instructionBound s = some (out, trace) at idle
  rw [scheduledRun_idle] at idle
  change (runUntilReturn p.code.base source sequential c.instructionBound 0 0 s).map
    _ = some (out, trace) at idle
  cases serial : runUntilReturn p.code.base source sequential c.instructionBound 0 0 s with
  | none => rw [serial] at idle; contradiction
  | some result =>
    obtain ⟨final, events⟩ := result
    rw [serial] at idle
    change some (final, events.map Event.public) = some (out, trace) at idle
    have eq := Option.some.inj idle
    cases eq
    have scope : ∀ ev ∈ events, AccessWithin (p.footprint c) ev :=
      fun ev member => permit_restrict_scope (runUntilReturn_permits serial ev member)
    obtain ⟨actual, replay, agree⟩ := runUntilReturn_replay external preserves serial scope
      ⟨rfl, fun _ _ => rfl⟩
    have wide := runUntilReturn_widen replay (target := permits a)
      (fun _ allowed => permits_restrict_widen allowed)
    refine ⟨actual, ?_, agree⟩
    change scheduledRun p a external c.instructionBound s = _
    rw [scheduledRun, wide]
    rfl

end Rlp.X86_64
