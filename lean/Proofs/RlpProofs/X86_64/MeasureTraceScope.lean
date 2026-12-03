import RlpProofs.X86_64.MeasureBaselineFields

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private def WriteScope (p : Placement) (c : Call) (address : Val) : Prop :=
  p.stack.Contains address ∨ ∃ w ∈ c.mutableRegions, w.Contains address

private def ReadScope (p : Placement) (c : Call) (address : Val) : Prop :=
  c.inputReadable address ∨ c.headerReadable address ∨ WriteScope p c address

private def scopedAuthority (p : Placement) (c : Call) (a : Authority) : Authority where
  executable address := a.executable address ∧ p.code.Contains address
  readable address := a.readable address ∧ ReadScope p c address
  writable address := a.writable address ∧ WriteScope p c address

private theorem entry_scope {f : Function} {c : Call} {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target f c p a s) : Entry target f c p (scopedAuthority p c a) s := by
  obtain ⟨kind, valid, place, stack, native⟩ := entry
  obtain ⟨code, frame, link, outside, linkInside, separate, exec, read, write⟩ := place
  refine ⟨kind, valid, ⟨code, frame, link, outside, linkInside, separate, ?_, ?_, ?_⟩, stack, native⟩
  · exact fun addr inside => ⟨exec addr inside, inside⟩
  · intro addr permission
    refine ⟨read addr permission, ?_⟩
    rcases permission with input | header | frame
    · exact .inl input
    · exact .inr (.inl header)
    · exact .inr (.inr (.inl frame))
  · intro addr permission
    obtain ⟨readable, writable⟩ := write addr permission
    exact ⟨⟨readable, .inr (.inr permission)⟩, ⟨writable, permission⟩⟩

private theorem permitted_lane {a : Authority} {access : Access}
    (allowed : permits a access = true) (address : Val) (lane : address ∈ access.addresses) :
    match access.kind with
    | .fetch => a.executable address
    | .read => a.readable address
    | .write => a.writable address := by
  classical
  unfold permits at allowed
  exact decide_eq_true_eq.mp allowed address lane

private theorem scope_widen {p : Placement} {c : Call} {a : Authority} {access : Access}
    (limited : permits (scopedAuthority p c a) access = true) : permits a access = true := by
  classical
  unfold permits
  rw [decide_eq_true_eq]
  intro address lane
  have covered := permitted_lane limited address lane
  cases access with
  | mk kind _ _ => cases kind <;> exact covered.1

private theorem scheduledRun_scope_widen {p : Placement} {c : Call} {a : Authority}
    {s out : Cpu} {external : Nat → Memory → Memory} {fuel : Nat} {trace : List Rlp.Baseline.Event}
    (run : scheduledRun p (scopedAuthority p c a) external fuel s = some (out, trace)) :
    scheduledRun p a external fuel s = some (out, trace) := by
  unfold scheduledRun at run ⊢
  cases raw : runUntilReturn p.code.base (permits (scopedAuthority p c a)) (resume external) fuel 0 0 s with
  | none => rw [raw] at run; contradiction
  | some result =>
    rw [runUntilReturn_widen raw (fun _ allowed => scope_widen allowed)]
    rwa [raw] at run

private theorem event_accesses (event : Event) (kind : AccessKind) (addr : Val)
    (inside : addr ∈ (event.accesses.filter (fun access => decide (access.kind = kind))).flatMap Access.addresses) :
    ∃ access ∈ event.accesses, access.kind = kind ∧ addr ∈ access.addresses := by
  obtain ⟨access, filtered, atAddr⟩ := List.mem_flatMap.mp inside
  obtain ⟨member, matching⟩ := List.mem_filter.mp filtered
  exact ⟨access, member, decide_eq_true_eq.mp matching, atAddr⟩

private theorem event_read_scope {p : Placement} {c : Call} {a : Authority} {event : Event}
    (allowed : event.accesses.all (permits (scopedAuthority p c a)) = true) {addr : Val}
    (inside : addr ∈ event.public.reads) : a.readable addr ∧ ReadScope p c addr := by
  obtain ⟨access, member, kind, lane⟩ := event_accesses event .read addr inside
  have permission := permitted_lane (List.all_eq_true.mp allowed access member) addr lane
  rwa [kind] at permission

private theorem event_write_scope {p : Placement} {c : Call} {a : Authority} {event : Event}
    (allowed : event.accesses.all (permits (scopedAuthority p c a)) = true) {addr : Val}
    (inside : addr ∈ event.public.writes) : a.writable addr ∧ WriteScope p c addr := by
  obtain ⟨access, member, kind, lane⟩ := event_accesses event .write addr inside
  have permission := permitted_lane (List.all_eq_true.mp allowed access member) addr lane
  rwa [kind] at permission

private theorem event_fetch_scope {p : Placement} {c : Call} {a : Authority} {event : Event}
    (allowed : event.accesses.all (permits (scopedAuthority p c a)) = true) {addr : Val}
    (inside : addr ∈ event.public.fetched) : p.code.Contains addr ∧ a.executable addr := by
  obtain ⟨access, member, kind, lane⟩ := event_accesses event .fetch addr inside
  have permission := permitted_lane (List.all_eq_true.mp allowed access member) addr lane
  rw [kind] at permission
  exact ⟨permission.2, permission.1⟩

private theorem measure_call {c : Call} (eq : function c = .measure) :
    ∃ items data scratch itemOffset dataOffset records bytes,
      c = .measure items data scratch itemOffset dataOffset records bytes := by
  cases c <;> simp [function] at eq
  exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- The actual read, write, and fetch addresses lie in the measure placement
with the original caller's authorization. Scratch-slot reads retain their
mutable-region classification for the separate initialization proof. -/
theorem measure_trace_placement {c : Call} {p : Placement} {a : Authority} {s out : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .measure c p a s) (schedule : Preserves (p.footprint c) external)
    (run : target.run p a external c.instructionBound s = some (out, trace)) :
    ∀ event ∈ trace,
      (∀ addr ∈ event.fetched, p.code.Contains addr ∧ a.executable addr) ∧
      (∀ addr ∈ event.reads, a.readable addr ∧
        (c.inputReadable addr ∨ c.headerReadable addr ∨ p.stack.Contains addr ∨
          ∃ w ∈ c.mutableRegions, w.Contains addr)) ∧
      (∀ addr ∈ event.writes, a.writable addr ∧
        (p.stack.Contains addr ∨ ∃ w ∈ c.mutableRegions, w.Contains addr)) := by
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call entry.1
  let c := Call.measure items data scratch iOff dOff records bytes
  let limited := scopedAuthority p c a
  obtain ⟨expected, observations, scopedRun, _⟩ := measure_scheduled (entry_scope entry) schedule
  have wide : scheduledRun p a external c.instructionBound s = some (expected, observations) :=
    scheduledRun_scope_widen scopedRun
  have same : observations = trace := congrArg Prod.snd (Option.some.inj (wide.symm.trans run))
  rw [← same]
  change scheduledRun p limited external c.instructionBound s = _ at scopedRun
  unfold scheduledRun at scopedRun
  cases raw : runUntilReturn p.code.base (permits limited) (resume external) c.instructionBound 0 0 s with
  | none => rw [raw] at scopedRun; contradiction
  | some result =>
    obtain ⟨final, steps⟩ := result
    rw [raw] at scopedRun
    change some (final, steps.map Event.public) = some (expected, observations) at scopedRun
    have mapped : steps.map Event.public = observations := congrArg Prod.snd (Option.some.inj scopedRun)
    rw [← mapped]
    intro event member
    obtain ⟨event, rawMember, rfl⟩ := List.mem_map.mp member
    have allowed := runUntilReturn_permits raw event rawMember
    exact ⟨fun _ inside => event_fetch_scope allowed inside,
      fun _ inside => event_read_scope allowed inside,
      fun _ inside => event_write_scope allowed inside⟩

/-- A read is initialized either by the caller's input loan or by a preceding
machine store. The order is the actual access trace's retirement order. -/
def InitializedReads (c : Call) (p : Placement) : List Val → List Rlp.Baseline.Event → Prop
  | _, [] => True
  | written, event :: tail =>
    (∀ addr ∈ event.reads,
      c.inputReadable addr ∨ c.headerReadable addr ∨ p.callerLink.Contains addr ∨ addr ∈ written) ∧
    InitializedReads c p (event.writes ++ written) tail

private theorem safeTrace_of_initialization {c : Call} {p : Placement} {a : Authority}
    {trace : List Rlp.Baseline.Event} {written : List Val}
    (initialized : InitializedReads c p written trace)
    (scope : ∀ event ∈ trace,
      event.pc ∈ event.fetched ∧ event.sp = p.stack.base ∧
      (∀ addr ∈ event.fetched, p.code.Contains addr ∧ a.executable addr) ∧
      (∀ addr ∈ event.reads, a.readable addr) ∧
      (∀ addr ∈ event.writes, a.writable addr ∧
        (p.stack.Contains addr ∨ ∃ w ∈ c.mutableRegions, w.Contains addr))) :
    SafeTrace c p a written trace := by
  induction trace generalizing written with
  | nil => trivial
  | cons event tail ih =>
    obtain ⟨first, rsp, fetch, read, write⟩ := scope event List.mem_cons_self
    refine ⟨first, fetch, (fun addr inside => ⟨read addr inside, initialized.1 addr inside⟩),
      write, ?_, ih initialized.2 (fun ev there => scope ev (List.mem_cons_of_mem _ there))⟩
    unfold StackAccess
    rw [rsp, BitVec.sub_self]
    simp

/-- For measure, the remaining history-sensitive part of spatial safety is
the initialization of the scratch slots that the native child loops read. -/
theorem measure_safeTrace_of_initialized {c : Call} {p : Placement} {a : Authority} {s out : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .measure c p a s) (schedule : Preserves (p.footprint c) external)
    (actual : target.run p a external c.instructionBound s = some (out, trace))
    (initialized : InitializedReads c p [] trace) : SafeTrace c p a [] trace := by
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call entry.1
  have native := entry.2.2.2.2
  obtain ⟨_, _, _, _, instruction⟩ := measure_trace_effects_timing native.pc native.loaded actual
  have stackSize : p.stack.bytes = 8 := entry.2.2.2.1
  have stackBase : s.regs.get .rsp = p.stack.base := by
    apply BitVec.eq_of_toNat_eq
    have top := native.stackTop
    omega
  have scopedTrace := measure_trace_placement entry schedule actual
  refine safeTrace_of_initialization initialized ?_
  intro event member
  obtain ⟨sp, first⟩ := instruction event member
  obtain ⟨fetch, read, write⟩ := scopedTrace event member
  exact ⟨first, sp.trans stackBase, fetch, (fun addr inside => (read addr inside).1), write⟩

private theorem refusal_initialized {c : Call} {p : Placement} {a : Authority} {trace : List Event}
    (scope : ∀ event ∈ trace, event.accesses.all (permits (refusalAuthority p c a)) = true)
    (written : List Val) : InitializedReads c p written (trace.map Event.public) := by
  induction trace generalizing written with
  | nil => trivial
  | cons event tail ih =>
    change ((∀ addr ∈ event.public.reads,
      c.inputReadable addr ∨ c.headerReadable addr ∨ p.callerLink.Contains addr ∨ addr ∈ written) ∧
      InitializedReads c p (event.public.writes ++ written) (tail.map Event.public))
    refine ⟨?_, ih (fun ev member => scope ev (List.mem_cons_of_mem _ member)) _⟩
    intro addr inside
    obtain ⟨access, member, kind, lane⟩ := event_accesses event .read addr inside
    have permission := permit_byte (List.all_eq_true.mp (scope event List.mem_cons_self) access member) addr lane
    rw [kind] at permission
    obtain input | header | link := permission.2
    · exact .inl input
    · exact .inr (.inl header)
    · exact .inr (.inr (.inl link))

/-- A capacity refusal's entire actual scheduled execution satisfies the
ASM Standard safety trace. -/
theorem measure_insufficient_safeTrace
    {items data scratch : Region} {itemOffset dataOffset : Nat}
    {records : Array Rlp.Reference.Record} {bytes : ByteArray}
    {p : Placement} {a : Authority} {s out : Cpu} {trace : List Rlp.Baseline.Event}
    {external : Nat → Memory → Memory}
    (entry : Entry target .measure
      (.measure items data scratch itemOffset dataOffset records bytes) p a s)
    (schedule : Preserves (p.footprint (.measure items data scratch itemOffset dataOffset records bytes)) external)
    (short : scratch.bytes < scratchSize records.size)
    (actual : target.run p a external
      (Call.measure items data scratch itemOffset dataOffset records bytes).instructionBound s = some (out, trace)) :
    SafeTrace (.measure items data scratch itemOffset dataOffset records bytes) p a [] trace := by
  let call := Call.measure items data scratch itemOffset dataOffset records bytes
  let limited := restrictAuthority a (p.footprint call)
  have restricted : Entry target .measure call p limited s := entry_restrict entry
  obtain ⟨serialOut, events, natural, _, _, _, _, _, _, scope, _⟩ := measure_insufficient_entry restricted short
  have enough : 10 ≤ call.instructionBound := by
    change 10 ≤ 2048 * (1 + records.size)
    omega
  have padded := runUntilReturn_moreFuel p.code.base (permits limited) sequential natural (call.instructionBound - 10)
  rw [show 10 + (call.instructionBound - 10) = call.instructionBound by omega] at padded
  have quiet : target.run p limited (fun _ m => m) call.instructionBound s =
      some (serialOut, events.map Event.public) := by
    change scheduledRun p limited (fun _ m => m) call.instructionBound s = _
    rw [scheduledRun_idle, padded]
    rfl
  obtain ⟨expected, scheduled, _⟩ := scheduled_transfer schedule quiet
  have eq : events.map Event.public = trace := congrArg Prod.snd (Option.some.inj (scheduled.symm.trans actual))
  exact measure_safeTrace_of_initialized entry schedule actual (eq ▸ refusal_initialized scope [])

private theorem initialized_public {c : Call} {p : Placement} {seen : Val → Prop} {tracked : List Val}
    {raw : List Event} (initialized : TraceInitialized (entryReadable c p) seen raw)
    (included : ∀ addr, seen addr → addr ∈ tracked) :
    InitializedReads c p tracked (raw.map Event.public) := by
  induction raw generalizing seen tracked with
  | nil => trivial
  | cons event tail ih =>
    refine ⟨?_, ih initialized.2 ?_⟩
    · intro addr member
      rcases initialized.1 addr member with entry | prior
      · rcases entry with input | header | caller
        · exact .inl input
        · exact .inr (.inl header)
        · exact .inr (.inr (.inl caller))
      · exact .inr (.inr (.inr (included _ prior)))
    · intro addr seen
      exact List.mem_append.mpr (seen.elim (fun old => .inr (included _ old)) Or.inl)

/-- Every scheduled native measurement trace obeys the full read
initialization, permission, and stack discipline. -/
theorem measure_safeTrace {c : Call} {p : Placement} {a : Authority} {s out : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .measure c p a s) (schedule : Preserves (p.footprint c) external)
    (actual : target.run p a external c.instructionBound s = some (out, trace)) :
    SafeTrace c p a [] trace := by
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call entry.1
  obtain ⟨final, events, scheduled, _, _, _, _, _, _, _, _, raw, observed, initialized, _⟩ :=
    measure_scheduled entry schedule
  have matchTrace : trace = events := congrArg Prod.snd (Option.some.inj (actual.symm.trans scheduled))
  apply measure_safeTrace_of_initialized entry schedule actual
  rw [matchTrace, ← observed]
  exact initialized_public initialized (fun _ impossible => False.elim impossible)

/-- The complete execution field of the x86-64 ASM Standard measurement
contract, for every admitted call and preserving schedule. -/
theorem measure_execution_field :
    ∀ c p a s external, Entry target .measure c p a s → Preserves (p.footprint c) external →
    ∃ final trace, target.run p a external c.instructionBound s = some (final, trace) ∧
      target.returned p s final ∧ c.resultAt (target.memory final) (target.status final) ∧
      trace.length ≤ c.instructionBound ∧ SafeTrace c p a [] trace ∧
      target.callsAndEffects .measure s trace ∧ target.timing s trace ∧ target.disclosures c s final trace ∧
      (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → target.memory final addr = target.memory s addr) ∧
      (∀ addr, p.code.Contains addr → target.memory final addr = target.memory s addr) := by
  intro c p a s external entry schedule
  obtain ⟨items, data, scratch, iOff, dOff, records, bytes, rfl⟩ := measure_call entry.1
  obtain ⟨final, trace, run, result, _, _, _, bound, frame, _⟩ := measure_scheduled entry schedule
  obtain ⟨returned, effects, timing⟩ := measure_return_effects_timing entry schedule run
  have separated := entry.2.2.1.2.2.2.2.2.1.2
  have scratchBorrow : scratch ∈ p.stack :: (Call.measure items data scratch iOff dOff records bytes).mutableRegions := by
    simp [Call.mutableRegions]
  refine ⟨final, trace, run, returned, result, bound, measure_safeTrace entry schedule run,
    effects, timing, measure_disclosure_field entry schedule run, ?_, ?_⟩
  · intro region member addr belongs
    have outside : ¬ scratch.Contains addr := by
      intro intersects
      exact separated scratch scratchBorrow region (List.mem_cons_of_mem _ member) addr ⟨intersects, belongs⟩
    exact frame addr ⟨region, by simp [member], belongs⟩ outside
  · intro addr belongs
    have outside : ¬ scratch.Contains addr := by
      intro intersects
      exact separated scratch scratchBorrow p.code List.mem_cons_self addr ⟨intersects, belongs⟩
    exact frame addr ⟨p.code, by simp, belongs⟩ outside

end Rlp.X86_64
