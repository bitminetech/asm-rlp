import RlpProofs.X86_64.MeasureSites

namespace Rlp.X86_64

open X86 Rlp.Baseline

/-- Certificate carried by each event from the encoder and its local callee. -/
structure EncoderEventSite (base : Val) (event : Event) : Prop where
  atSite : ∃ routine site form,
    allowedRoutine .encode routine ∧ site ∈ routine.sites ∧ siteAt site.offset = some site ∧
    decodeForm site.bytes 0 = some (form, site.length) ∧ routine.validEdge site form = true ∧
    event.pc = base + BitVec.ofNat 64 site.offset ∧
    event.public.fetched = (Access.mk .fetch event.pc site.length).addresses ∧
    event.pc ∈ event.public.fetched ∧
    (timingClass form = .publicLength → site.offset ∈ publicLengthSites)

def encoderSuffixSites : List Site := Routine.encode.sites.filter (fun s => decide (0x3bf ≤ s.offset))
def encoderSuffixStarts : List Nat := encoderSuffixSites.map Site.offset

private def suffixEdge (site : Site) (form : Form) : Bool :=
  match form with
  | .ret => true
  | .call _ => false
  | .jump relative => encoderSuffixStarts.contains (site.target relative)
  | .branch _ relative =>
    encoderSuffixStarts.contains (site.target relative) && encoderSuffixStarts.contains site.next
  | _ => encoderSuffixStarts.contains site.next

private def suffixCheck (site : Site) : Bool :=
  decide (siteAt site.offset = some site) &&
    match decodeForm site.bytes 0 with
    | none => false
    | some (form, _) => suffixEdge site form &&
      decide (timingClass form = .publicLength → site.offset ∈ publicLengthSites)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
private theorem suffix_checked : encoderSuffixSites.all suffixCheck = true := by decide +kernel

private theorem suffix_small : encoderSuffixStarts.all (fun off => decide (off < 2^64)) = true := by decide +kernel

theorem encoder_delta_eq {base rip : Val} {n : Nat}
    (offset : (rip-base).toNat = n) : rip = base + BitVec.ofNat 64 n := by
  rw [← offset, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem encoder_fetch_offset {base : Val} {state : Cpu} {site : Site} {form : Form} {length : Nat}
    (pc : (state.rip - base).toNat = site.offset) (located : siteAt site.offset = some site)
    (fetched : fetchForm base state = some (form, length)) :
    decodeForm site.bytes 0 = some (form, length) := by
  simp only [fetchForm, pc, located, Bind.bind, Option.bind] at fetched
  by_cases same : readBytes state.mem state.rip site.length = site.bytes
  · simpa [guard, same] using fetched
  · simp [guard, same] at fetched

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

theorem encoder_observation_fetch (form : Form) (length : Nat) (state : Cpu) :
    (observation form length state).public.fetched = (Access.mk .fetch state.rip length).addresses := by
  unfold Event.public observation
  change ((⟨.fetch, state.rip, length⟩ :: form.accesses length state).filter
    (fun access => decide (access.kind = .fetch))).flatMap Access.addresses = _
  rw [List.filter_cons_of_pos (by rfl), List.flatMap_cons, nonfetch_tail]
  simp

private theorem next_suffix_site {base : Val} {state : Cpu} {site : Site} {form : Form}
    (pc : state.rip = base + BitVec.ofNat 64 site.offset)
    (edge : suffixEdge site form = true) (notReturn : form ≠ .ret) :
    (targetRip state site.length form - base).toNat ∈ encoderSuffixStarts := by
  have atNext (fall : site.next ∈ encoderSuffixStarts) :
      (state.rip + BitVec.ofNat 64 site.length - base).toNat ∈ encoderSuffixStarts := by
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
    have bound : site.next < 2^64 := decide_eq_true_eq.mp (List.all_eq_true.mp suffix_small _ fall)
    rw [BitVec.toNat_ofNat]
    change site.next % (2^64) ∈ _
    rwa [Nat.mod_eq_of_lt bound]
  have atTarget (relative : Val) :
      (state.rip + BitVec.ofNat 64 site.length + relative - base).toNat = site.target relative := by
    have plus : state.rip + BitVec.ofNat 64 site.length + relative =
        (BitVec.ofNat 64 site.next + relative) + base := by
      rw [pc]
      simp only [Site.next, BitVec.ofNat_add]
      ac_rfl
    rw [plus, BitVec.add_sub_cancel]
    rfl
  cases form <;> dsimp only [targetRip, suffixEdge] at edge ⊢
  all_goals try simp only [List.contains_iff_mem, Bool.and_eq_true] at edge
  all_goals try exact atNext edge
  case ret => exact False.elim (notReturn rfl)
  case call relative => contradiction
  case jump relative => rwa [atTarget]
  case branch cc relative =>
    cases h : cc.eval state.flags
    · simpa only [h, Bool.false_eq_true, if_false] using atNext edge.2
    · simpa only [h, if_true, atTarget] using edge.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2100000 in
theorem encode_suffix_sites {base : Val} {state out : Cpu} {allowed : Access → Bool}
    {schedule : Schedule} {fuel tick : Nat} {trace : List Event}
    (entryPC : (state.rip - base).toNat ∈ encoderSuffixStarts)
    (run : runUntilReturn base allowed schedule fuel 0 tick state = some (out, trace)) :
    ∀ event ∈ trace, EncoderEventSite base event := by
  induction fuel generalizing tick state out trace with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at run
    let prepared := { state with mem := schedule tick state }
    change (do
      let (form, event, next) ← stepLoaded base allowed prepared
      if form = .ret ∧ 0 = 0 then some (next, [event])
      else
        let (final, tail) ← runUntilReturn base allowed schedule fuel (form.depthAfter 0) (tick+1) next
        some (final, event :: tail)) = some (out, trace) at run
    cases stepped : stepLoaded base allowed prepared with
    | none => rw [stepped] at run; contradiction
    | some row =>
      obtain ⟨form, event, next⟩ := row
      rw [stepped] at run
      simp only [Bind.bind, Option.bind] at run
      obtain ⟨site, member, offset⟩ := List.mem_map.mp entryPC
      have actual := (List.mem_filter.mp member).1
      obtain ⟨_, positive, expected, decoded, validEdge⟩ := site_checked actual
      have static := List.all_eq_true.mp suffix_checked site member
      simp only [suffixCheck, decoded, Bool.and_eq_true, decide_eq_true_eq] at static
      obtain ⟨located, edge, timing⟩ := static
      obtain ⟨length, fetched, observed, _, live, retires, semantic⟩ := stepLoaded_facts stepped
      have offsetEq : (prepared.rip - base).toNat = site.offset := offset.symm
      have decodedSame := Option.some.inj ((encoder_fetch_offset offsetEq located fetched).symm.trans decoded)
      have sameForm : expected = form := (congrArg Prod.fst decodedSame).symm
      subst expected
      obtain rfl : length = site.length := congrArg Prod.snd decodedSame
      have atPC : prepared.rip = base + BitVec.ofNat 64 site.offset := encoder_delta_eq offsetEq
      have here : EncoderEventSite base event := by
        refine ⟨Routine.encode, site, form, .inl rfl, actual, located, decoded, validEdge, ?_, ?_, ?_, timing⟩
        · rw [observed]
          exact atPC
        · rw [observed]
          exact encoder_observation_fetch form site.length prepared
        · rw [observed, encoder_observation_fetch]
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr positive, by simp [observation]⟩
      by_cases done : form = .ret
      · rw [if_pos (by simp [done])] at run
        have equal : [event] = trace := congrArg Prod.snd (Option.some.inj run)
        rw [← equal]
        intro ev included
        obtain rfl := List.mem_singleton.mp included
        exact here
      · rw [if_neg (by simp [done])] at run
        have depth : form.depthAfter 0 = 0 := by
          cases form <;> try rfl
          contradiction
        rw [depth] at run
        have nextPC : (next.rip - base).toNat ∈ encoderSuffixStarts := by
          rw [← semantic, step_rip_of_retiring prepared form site.length live (semantic.symm ▸ retires)]
          exact next_suffix_site atPC edge done
        cases recursive : runUntilReturn base allowed schedule fuel 0 (tick+1) next with
        | none => rw [recursive] at run; contradiction
        | some row =>
          obtain ⟨final, tail⟩ := row
          rw [recursive] at run
          change some (final, event :: tail) = some (out, trace) at run
          have equal : event :: tail = trace := congrArg Prod.snd (Option.some.inj run)
          rw [← equal]
          intro ev included
          rcases List.mem_cons.mp included with rfl | later
          · exact here
          · exact ih nextPC recursive ev later

set_option maxRecDepth 12000 in
theorem encoder_entry_observation {base : Val} {state : Cpu} {off width : Nat} {form : Form}
    (pc : state.rip = base + BitVec.ofNat 64 off)
    (listed : off ∈ (Routine.encode.sites.take 12).map Site.offset)
    (decoded : imageDecode off = some (form,width))
    (timing : timingClass form = .publicLength → off ∈ publicLengthSites) :
    EncoderEventSite base (observation form width state) := by
  obtain ⟨site, locate, siteOff, siteWidth, decode⟩ := imageDecode_site decoded
  have encoded : site ∈ Routine.encode.sites := by
    have unique : ∀ s ∈ Routine.encode.sites.take 12, siteAt s.offset = some s := by
      have checked : (Routine.encode.sites.take 12).all (fun s => decide (siteAt s.offset = some s)) = true := by
        decide +kernel
      exact fun s member => decide_eq_true_eq.mp (List.all_eq_true.mp checked s member)
    obtain ⟨other, inside, same⟩ := List.mem_map.mp listed
    have sameSite := Option.some.inj ((unique other inside).symm.trans (same.symm ▸ locate))
    rw [← sameSite]
    exact List.mem_of_mem_take inside
  obtain ⟨_, positive, expected, deduced, validEdge⟩ := site_checked encoded
  have forms := Option.some.inj (deduced.symm.trans (siteWidth.symm ▸ decode))
  have equal : expected = form := congrArg Prod.fst forms
  subst expected
  have actual : decodeForm site.bytes 0 = some (form,site.length) := by rwa [siteWidth]
  refine ⟨Routine.encode, site, form, .inl rfl, encoded, ?_, actual, validEdge, ?_, ?_, ?_, ?_⟩
  · rwa [siteOff]
  · change state.rip = _
    rwa [siteOff]
  · rw [siteWidth]
    exact encoder_observation_fetch form width state
  · rw [encoder_observation_fetch]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (siteWidth ▸ positive), by simp [observation]⟩
  · rwa [siteOff]

theorem encoder_effects_timing_of_sites {base : Val} {state : Cpu} {events : List Event}
    (initial : state.rip = base + BitVec.ofNat 64 Routine.encode.offset)
    (loaded : ImageLoaded base state.mem)
    (sites : ∀ event ∈ events, EncoderEventSite base event) :
    supportedEffects .encode state (events.map Event.public) ∧ scalarTiming state (events.map Event.public) := by
  have origin : state.rip - BitVec.ofNat 64 Routine.encode.offset = base := by
    rw [initial, BitVec.add_sub_cancel]
  constructor
  · intro event member
    obtain ⟨raw, seen, rfl⟩ := List.mem_map.mp member
    obtain ⟨r, site, form, allowed, inside, located, decoded, edge, pc, _, _, _⟩ := (sites raw seen).atSite
    refine ⟨r, site, form, allowed, inside, ?_, ?_, edge⟩
    · simpa only [routine, origin] using pc
    · rw [show state.rip - BitVec.ofNat 64 (routine .encode).offset = base from origin]
      change fetchForm base {state with rip := raw.pc} = _
      exact (fetchForm_at (state := {state with rip := raw.pc}) loaded pc located).trans decoded
  · refine ⟨.encode, ?_⟩
    dsimp only
    intro event member
    obtain ⟨raw, seen, rfl⟩ := List.mem_map.mp member
    obtain ⟨r, site, form, allowed, inside, located, decoded, edge, pc, bytes, _, timing⟩ := (sites raw seen).atSite
    refine ⟨site.offset, form, site.length, ?_, ?_, bytes, timing⟩
    · rw [origin]
      exact pc
    · rw [origin]
      change fetchForm base {state with rip := raw.pc} = _
      exact (fetchForm_at (state := {state with rip := raw.pc}) loaded pc located).trans decoded

end Rlp.X86_64
