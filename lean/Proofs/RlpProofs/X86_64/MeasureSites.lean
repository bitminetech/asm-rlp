import RlpProofs.X86_64.MeasureControl
import RlpProofs.X86_64.MeasureFrame

namespace Rlp.X86_64

open X86 Rlp.Baseline

private def isCall : Form → Bool
  | .call _ => true
  | _ => false

private def measureSiteCheck (site : Site) : Bool :=
  decide (siteAt site.offset = some site) &&
    match decodeForm site.bytes 0 with
    | some (form, _) =>
      ((!isCall form && calleeSaved.all form.keepsRegister) &&
        (decide (form = .ret) || form.keepsRegister .rsp)) &&
        decide (timingClass form = .publicLength → site.offset ∈ publicLengthSites)
    | none => false

set_option maxRecDepth 12000 in
private theorem measure_sites_checked : Routine.measure.sites.all measureSiteCheck = true := by
  decide +kernel

private theorem measure_site_facts {site : Site} {form : Form}
    (member : site ∈ Routine.measure.sites) (decode : decodeForm site.bytes 0 = some (form, site.length)) :
    siteAt site.offset = some site ∧ (∀ relative, form ≠ .call relative) ∧
      (∀ r ∈ calleeSaved, form.keepsRegister r = true) ∧
      (form ≠ .ret → form.keepsRegister .rsp = true) ∧
      (timingClass form = .publicLength → site.offset ∈ publicLengthSites) := by
  have checked := List.all_eq_true.mp measure_sites_checked site member
  simp only [measureSiteCheck, decode, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
  refine ⟨checked.1, ?_, List.all_eq_true.mp checked.2.1.1.2, ?_, checked.2.2⟩
  · intro relative equal
    subst form
    cases checked.2.1.1.1
  · exact fun notReturn => checked.2.1.2.resolve_left notReturn

private theorem delta_eq {base rip : Val} {n : Nat}
    (offset : (rip - base).toNat = n) : rip = base + BitVec.ofNat 64 n := by
  rw [← offset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem delta_offset {base : Val} {n : Nat} (bound : n < 2 ^ 64) :
    (base + BitVec.ofNat 64 n - base).toNat = n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

private theorem fetch_offset {base : Val} {state : Cpu} {site : Site} {form : Form} {length : Nat}
    (pc : (state.rip - base).toNat = site.offset)
    (located : siteAt site.offset = some site)
    (fetched : fetchForm base state = some (form, length)) :
    decodeForm site.bytes 0 = some (form, length) := by
  simp only [fetchForm, pc, located, Bind.bind, Option.bind] at fetched
  by_cases same : readBytes state.mem state.rip site.length = site.bytes
  · simpa [guard, same] using fetched
  · simp [guard, same] at fetched

private theorem next_measure_site {base : Val} {state : Cpu} {site : Site} {form : Form}
    (pc : state.rip = base + BitVec.ofNat 64 site.offset)
    (edge : Routine.measure.validEdge site form = true)
    (notReturn : form ≠ .ret)
    (noCall : ∀ relative, form ≠ .call relative) :
    (targetRip state site.length form - base).toNat ∈ Routine.measure.sites.map Site.offset := by
  let starts := Routine.measure.sites.map Site.offset
  have atNext (fall : site.next ∈ starts) :
      (state.rip + BitVec.ofNat 64 site.length - base).toNat ∈ starts := by
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
    have bounds : site.next < 2 ^ 64 := by
      have allSmall : starts.all (fun off => decide (off < 2 ^ 64)) = true := by decide +kernel
      exact decide_eq_true_eq.mp (List.all_eq_true.mp allSmall _ fall)
    rw [BitVec.toNat_ofNat]
    change site.next % (2 ^ 64) ∈ starts
    rwa [Nat.mod_eq_of_lt bounds]
  have atTarget (relative : Val) :
      (state.rip + BitVec.ofNat 64 site.length + relative - base).toNat = site.target relative := by
    have plus : state.rip + BitVec.ofNat 64 site.length + relative =
        (BitVec.ofNat 64 site.next + relative) + base := by
      rw [pc]
      simp only [Site.next, BitVec.ofNat_add]
      ac_rfl
    rw [plus, BitVec.add_sub_cancel]
    rfl
  cases form <;> dsimp only [targetRip, Routine.validEdge] at edge ⊢
  all_goals try simp only [List.contains_iff_mem, Bool.and_eq_true] at edge
  all_goals try exact atNext edge
  case ret => exact False.elim (notReturn rfl)
  case call relative => exact False.elim (noCall relative rfl)
  case jump relative => rwa [atTarget]
  case branch cc relative =>
    cases h : cc.eval state.flags
    · simpa only [h, Bool.false_eq_true, if_false] using atNext edge.2
    · simpa only [h, if_true, atTarget] using edge.1

private theorem nonfetch_tail (form : Form) (length : Nat) (state : Cpu) :
    (form.accesses length state).filter (fun a => decide (a.kind = .fetch)) = [] := by
  cases form with
  | move _ dst src => cases dst <;> cases src <;> rfl
  | binary kind _ dst src =>
    by_cases testing : kind = .cmp ∨ kind = .test
    · cases dst <;> cases src <;> simp only [Form.accesses, if_pos testing] <;> rfl
    · cases dst <;> cases src <;> simp only [Form.accesses, if_neg testing] <;> rfl
  | zeroByte _ _ src | scan _ _ src | conditionalMove _ _ _ src => cases src <;> rfl
  | count _ _ dst | shift _ _ dst _ => cases dst <;> rfl
  | _ => rfl

private theorem public_fetch (form : Form) (length : Nat) (state : Cpu) :
    (observation form length state).public.fetched = (Access.mk .fetch state.rip length).addresses := by
  unfold Event.public observation
  change ((⟨.fetch, state.rip, length⟩ :: form.accesses length state).filter
    (fun access => decide (access.kind = .fetch))).flatMap Access.addresses = _
  rw [List.filter_cons_of_pos (by rfl), List.flatMap_cons]
  have other : (form.accesses length state).filter
      (fun access => decide (access.kind = .fetch)) = [] := nonfetch_tail form length state
  rw [other]
  simp

/-- Every observed instruction of a retiring measure run belongs to the
linked measure routine, together with its exact decoded width and edge. -/
theorem measure_run_sites {base : Val} {state out : Cpu} {allowed : Access → Bool}
    {schedule : Schedule} {fuel tick : Nat} {trace : List Event}
    (entryPC : (state.rip - base).toNat ∈ Routine.measure.sites.map Site.offset)
    (run : runUntilReturn base allowed schedule fuel 0 tick state = some (out, trace)) :
    out.flags.df = state.flags.df ∧ (∀ r ∈ calleeSaved, out.regs.get r = state.regs.get r) ∧
    ∀ event ∈ trace, ∃ site form, site ∈ Routine.measure.sites ∧ siteAt site.offset = some site ∧
      decodeForm site.bytes 0 = some (form, site.length) ∧ Routine.measure.validEdge site form = true ∧
      event.pc = base + BitVec.ofNat 64 site.offset ∧ event.sp = state.regs.get .rsp ∧
      event.public.fetched = (Access.mk .fetch event.pc site.length).addresses ∧
      event.pc ∈ event.public.fetched ∧
      (timingClass form = .publicLength → site.offset ∈ publicLengthSites) := by
  induction fuel generalizing tick state out trace with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at run
    let prepared := { state with mem := schedule tick state }
    change (do
      let (form, event, next) ← stepLoaded base allowed prepared
      if form = .ret ∧ 0 = 0 then some (next, [event])
      else
        let (final, tail) ← runUntilReturn base allowed schedule fuel (form.depthAfter 0) (tick + 1) next
        some (final, event :: tail)) = some (out, trace) at run
    cases stepped : stepLoaded base allowed prepared with
    | none => rw [stepped] at run; contradiction
    | some row =>
      obtain ⟨form, event, next⟩ := row
      rw [stepped] at run
      simp only [Bind.bind, Option.bind] at run
      obtain ⟨site, member, offset⟩ := List.mem_map.mp entryPC
      obtain ⟨_, positive, expected, decoded, edge⟩ := site_checked member
      obtain ⟨located, noCall, keeps, keepsStack, timing⟩ := measure_site_facts member decoded
      obtain ⟨length, fetched, observed, _, live, retires, semantic⟩ := stepLoaded_facts stepped
      have offsetEq : (prepared.rip - base).toNat = site.offset := offset.symm
      have decodedSame := Option.some.inj ((fetch_offset offsetEq located fetched).symm.trans decoded)
      have sameForm : expected = form := (congrArg Prod.fst decodedSame).symm
      subst expected
      obtain rfl : length = site.length := congrArg Prod.snd decodedSame
      have atPC : prepared.rip = base + BitVec.ofNat 64 site.offset := delta_eq offsetEq
      have lock := lock_allowed live retires semantic
      have direction : next.flags.df = state.flags.df := by
        rw [← semantic]
        exact step_preserves_df live lock
      have saved : ∀ r ∈ calleeSaved, next.regs.get r = state.regs.get r := by
        intro r member
        rw [← semantic]
        exact step_keeps_register live lock (keeps r member)

      have thisEvent : ∃ site form, site ∈ Routine.measure.sites ∧ siteAt site.offset = some site ∧
          decodeForm site.bytes 0 = some (form, site.length) ∧ Routine.measure.validEdge site form = true ∧
          event.pc = base + BitVec.ofNat 64 site.offset ∧ event.sp = state.regs.get .rsp ∧
          event.public.fetched = (Access.mk .fetch event.pc site.length).addresses ∧
          event.pc ∈ event.public.fetched ∧
          (timingClass form = .publicLength → site.offset ∈ publicLengthSites) := by
        refine ⟨site, form, member, located, decoded, edge, ?_, ?_, ?_, ?_, timing⟩
        · rw [observed]
          exact atPC
        · rw [observed]
          rfl
        · rw [observed]
          exact public_fetch form site.length prepared
        · rw [observed, public_fetch]
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr positive, by simp [observation]⟩
      by_cases done : form = .ret
      · rw [if_pos (by simp [done])] at run
        have equal : [event] = trace := congrArg Prod.snd (Option.some.inj run)
        have result : next = out := congrArg Prod.fst (Option.some.inj run)
        refine ⟨result ▸ direction, result ▸ saved, ?_⟩
        rw [← equal]
        intro ev included
        obtain rfl := List.mem_singleton.mp included
        exact thisEvent
      · rw [if_neg (by simp [done])] at run
        have depth : form.depthAfter 0 = 0 := by
          cases form <;> try rfl
          rename_i relative
          exact False.elim (noCall relative rfl)
        rw [depth] at run
        have nextPC : (next.rip - base).toNat ∈ Routine.measure.sites.map Site.offset := by
          rw [← semantic, step_rip_of_retiring prepared form site.length live (semantic.symm ▸ retires)]
          exact next_measure_site atPC edge done noCall
        cases recursive : runUntilReturn base allowed schedule fuel 0 (tick + 1) next with
        | none => rw [recursive] at run; contradiction
        | some result =>
          obtain ⟨final, tail⟩ := result
          rw [recursive] at run
          change some (final, event :: tail) = some (out, trace) at run
          have equal : event :: tail = trace := congrArg Prod.snd (Option.some.inj run)
          have result : final = out := congrArg Prod.fst (Option.some.inj run)
          obtain ⟨tailDF, tailSaved, tailSites⟩ := ih nextPC recursive
          refine ⟨result ▸ tailDF.trans direction, result ▸ (fun r member =>
            (tailSaved r member).trans (saved r member)), ?_⟩
          rw [← equal]
          intro ev included
          rcases List.mem_cons.mp included with rfl | later
          · exact thisEvent
          · have unchanged : next.regs.get .rsp = state.regs.get .rsp := by
              rw [← semantic]
              exact step_keeps_register live lock (keepsStack done)
            obtain ⟨site, form, member, location, decode, edge, pc, sp, fetched, first, timing⟩ := tailSites ev later
            exact ⟨site, form, member, location, decode, edge, pc, sp.trans unchanged, fetched, first, timing⟩

/-- Fetch and timing classifications for any successful loaded measure run.
The same instruction-site certificates apply under a preserving schedule. -/
theorem measure_trace_effects_timing {place : Placement}
    {state out : Cpu} {authority : Crypto.Baseline.Authority}
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    {fuel : Nat} {trace : List Rlp.Baseline.Event}
    (entryPC : state.rip = place.code.base + BitVec.ofNat 64 Routine.measure.offset)
    (image : ImageLoaded place.code.base state.mem)
    (run : scheduledRun place authority external fuel state = some (out, trace)) :
    out.flags.df = state.flags.df ∧ (∀ r ∈ calleeSaved, out.regs.get r = state.regs.get r) ∧
      supportedEffects .measure state trace ∧ scalarTiming state trace ∧
      (∀ event ∈ trace, event.sp = state.regs.get .rsp ∧ event.pc ∈ event.fetched) := by
  have origin : state.rip - BitVec.ofNat 64 Routine.measure.offset = place.code.base := by
    rw [entryPC, BitVec.add_sub_cancel]
  have start : (state.rip - place.code.base).toNat ∈ Routine.measure.sites.map Site.offset := by
    rw [entryPC, delta_offset (by decide : Routine.measure.offset < 2 ^ 64)]
    decide +kernel
  unfold scheduledRun at run
  cases core : runUntilReturn place.code.base (permits authority) (resume external) fuel 0 0 state with
  | none => rw [core] at run; contradiction
  | some result =>
    obtain ⟨actual, events⟩ := result
    rw [core] at run
    change some (actual, events.map Event.public) = some (out, trace) at run
    have pub : events.map Event.public = trace := congrArg Prod.snd (Option.some.inj run)
    have result : actual = out := congrArg Prod.fst (Option.some.inj run)
    obtain ⟨direction, saved, facts⟩ := measure_run_sites start core
    refine ⟨result ▸ direction, result ▸ saved, ?_, .intro .measure ?_, ?_⟩
    · change ∀ event ∈ trace, ∃ r site form,
        allowedRoutine .measure r ∧ site ∈ r.sites ∧
        event.pc = (state.rip - BitVec.ofNat 64 Routine.measure.offset) + BitVec.ofNat 64 site.offset ∧
        fetchForm (state.rip - BitVec.ofNat 64 Routine.measure.offset) { state with rip := event.pc } =
          some (form, site.length) ∧ r.validEdge site form = true
      rw [origin, ← pub]
      intro event member
      obtain ⟨raw, inTrace, rfl⟩ := List.mem_map.mp member
      obtain ⟨site, form, inRoutine, located, decode, edge, pc, _, _, _, _⟩ := facts raw inTrace
      exact ⟨.measure, site, form, .inl rfl, inRoutine, pc,
        (fetchForm_at (state := { state with rip := raw.pc }) image pc located).trans decode, edge⟩
    · change ∀ event ∈ trace, ∃ off form length,
        event.pc = (state.rip - BitVec.ofNat 64 Routine.measure.offset) + BitVec.ofNat 64 off ∧
        fetchForm (state.rip - BitVec.ofNat 64 Routine.measure.offset) { state with rip := event.pc } =
          some (form, length) ∧ event.fetched = (Access.mk .fetch event.pc length).addresses ∧
        (timingClass form = .publicLength → off ∈ publicLengthSites)
      rw [origin, ← pub]
      intro event member
      obtain ⟨raw, inTrace, rfl⟩ := List.mem_map.mp member
      obtain ⟨site, form, _, located, decode, _, pc, _, fetched, _, timing⟩ := facts raw inTrace
      exact ⟨site.offset, form, site.length, pc, (fetchForm_at (state := { state with rip := raw.pc }) image pc located).trans decode, fetched, timing⟩
    · rw [← pub]
      intro event member
      obtain ⟨raw, inTrace, rfl⟩ := List.mem_map.mp member
      obtain ⟨site, form, inRoutine, located, decode, edge, pc, stack, fetched, first, timing⟩ := facts raw inTrace
      exact ⟨stack, first⟩

end Rlp.X86_64
