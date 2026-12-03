import RlpProofs.X86_64.EncodePublicTrace
import RlpProofs.X86_64.MeasureTraceScope
import RlpProofs.X86_64.EncodeSizeStackTrace

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem encode_initialized_public {call : Call} {place : Placement} {events : List Event}
    {written : List Val}
    (groups : TraceInitialized (entryReadable call place) (fun a => a ∈ written) events) :
    InitializedReads call place written (events.map Event.public) := by
  induction events generalizing written with
  | nil => trivial
  | cons e tail ih =>
    refine ⟨?_, ih (groups.2.mono (fun a => fun
      | .inl old => List.mem_append_right _ old
      | .inr current => List.mem_append_left _ current))⟩
    intro a hr
    rcases groups.1 a hr with (input | header | link) | old
    · exact .inl input
    · exact .inr (.inl header)
    · exact .inr (.inr (.inl link))
    · exact .inr (.inr (.inr old))

theorem encode_safe_from_history {call : Call} {place : Placement} {authority : Authority}
    {before final : Cpu} {observed : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .encode call place authority before)
    (allowedSchedule : Preserves (place.footprint call) external)
    (run : target.run place authority external call.instructionBound before = some (final, observed))
    (initialized : InitializedReads call place [] observed)
    (stack : StackTrace place.stack observed) :
    SafeTrace call place authority [] observed := by
  obtain ⟨items, data, scratch, output, iOff, dOff, records, bytes, rfl⟩ := encode_call_cases entry.1
  let c := Call.encode items data scratch output iOff dOff records bytes
  let limited := scopedAuthority place c authority
  obtain ⟨scopedFinal, scopedEvents, _, scopedRun, _, _, _, _, _, _, supported, _, _, _⟩ :=
    encode_scheduled (entry_scope entry) allowedSchedule
  have wide : target.run place authority external c.instructionBound before = some (scopedFinal, scopedEvents) :=
    scheduledRun_scope_widen scopedRun
  have same : scopedEvents = observed := congrArg Prod.snd (Option.some.inj (wide.symm.trans run))
  have first : ∀ e ∈ observed, e.pc ∈ e.fetched := by
    intro e member
    rw [← same] at member
    obtain ⟨serial, raw, serialRun, _, _, _, _, sites, rawEq, _⟩ := encode_serial
      (entry_restrict (entry_scope entry))
    have idle : target.run place (restrictAuthority limited (place.footprint c)) (fun _ m => m)
        c.instructionBound before = some (serial, raw.map Event.public) := by
      change scheduledRun place (restrictAuthority limited (place.footprint c)) (fun _ m => m) _ _ = _
      rw [scheduledRun_idle, serialRun]
      rfl
    obtain ⟨x, xRun, _⟩ := scheduled_transfer (p := place) (c := c) allowedSchedule idle
    have traceEq : raw.map Event.public = scopedEvents := congrArg Prod.snd (Option.some.inj (xRun.symm.trans scopedRun))
    rw [← traceEq] at member
    obtain ⟨rawEv, seen, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, _, _, _, _, _, _, _, _, _, first, _⟩ := (sites rawEv seen).atSite
    exact first
  change scheduledRun place limited external c.instructionBound before = _ at scopedRun
  unfold scheduledRun at scopedRun
  cases native : runUntilReturn place.code.base (permits limited) (resume external) c.instructionBound 0 0 before with
  | none => rw [native] at scopedRun; contradiction
  | some result =>
    obtain ⟨machine, raw⟩ := result
    rw [native] at scopedRun
    change some (machine, raw.map Event.public) = some (scopedFinal, scopedEvents) at scopedRun
    have publicTrace : raw.map Event.public = observed :=
      (congrArg Prod.snd (Option.some.inj scopedRun)).trans same
    have permissions := fun ev member => runUntilReturn_permits native ev member
    rw [← publicTrace] at first initialized stack ⊢
    clear native scopedRun publicTrace same wide run
    generalize start : ([] : List Val) = written at initialized ⊢
    clear start
    induction raw generalizing written with
    | nil => trivial
    | cons event later ih =>
      obtain ⟨ready, suffix⟩ := initialized
      have scope := permissions event List.mem_cons_self
      refine ⟨first event.public (by simp), (fun addr read => event_fetch_scope scope read),
        (fun addr read => ⟨(event_read_scope scope read).1, ready addr read⟩),
        (fun addr write => event_write_scope scope write), stack.1, ?_⟩
      apply ih stack.2 (fun ev member => first ev (List.mem_cons_of_mem _ member))
      · exact fun ev member => permissions ev (List.mem_cons_of_mem _ member)
      · exact suffix

end Rlp.X86_64
