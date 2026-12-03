import RlpProofs.X86_64.EncodeSizeFinish

namespace Rlp.X86_64

open X86 Rlp.Baseline

def SizeEventSite (base : Val) (event : Event) : Prop :=
  ∃ routine site form,
    allowedRoutine .encodeSize routine ∧ site ∈ routine.sites ∧
    event.pc = base + BitVec.ofNat 64 site.offset ∧
    siteAt site.offset = some site ∧ decodeForm site.bytes 0 = some (form, site.length) ∧
    routine.validEdge site form = true ∧
    event.public.fetched = (Access.mk .fetch event.pc site.length).addresses ∧
    event.pc ∈ event.public.fetched ∧ (timingClass form = .publicLength → site.offset ∈ publicLengthSites)

def sizeSites : List (Nat × Nat) :=
  [(0x360, 1), (0x361, 1), (0x362, 4), (0x366, 3), (0x369, 3), (0x36c, 5),
   (0x371, 3), (0x374, 2), (0x376, 4), (0x37a, 4), (0x37e, 2), (0x380, 4), (0x384, 2),
   (0x386, 5), (0x38b, 4), (0x38f, 1), (0x390, 1), (0x391, 1)]

private def siteCert (row : Nat × Nat) : Bool :=
  match siteAt row.1 with
  | none => false
  | some site =>
    decide (site ∈ Routine.encodeSize.sites ∧ site.offset = row.1 ∧ site.length = row.2) &&
      match decodeForm site.bytes 0 with
      | none => false
      | some (form, width) =>
        decide (width = row.2 ∧ timingClass form = .scalar) && Routine.encodeSize.validEdge site form

set_option maxRecDepth 12000 in
private theorem sizeSites_cert : sizeSites.all siteCert = true := by decide +kernel

theorem wrapper_site_spec (base sp : Val) {off width : Nat}
    (member : (off, width) ∈ sizeSites) (accesses : List Access)
    (dataOnly : ∀ ac ∈ accesses, ac.kind ≠ .fetch) :
    SizeEventSite base (stackEvent sp (traceMark base off width accesses)) := by
  have cert := List.all_eq_true.mp sizeSites_cert (off, width) member
  cases someSite : siteAt off with
  | none => simp [siteCert, someSite] at cert
  | some site =>
    cases h : decodeForm site.bytes 0 with
    | none => simp [siteCert, someSite, h] at cert
    | some found =>
      obtain ⟨form, decodedWidth⟩ := found
      simp only [siteCert, someSite, h, Bool.and_eq_true, decide_eq_true_eq] at cert
      obtain ⟨⟨appears, atOffset, atWidth⟩, ⟨len, fixed⟩, edge⟩ := cert
      let event := stackEvent sp (traceMark base off width accesses)
      have noFetch : accesses.filter (fun access => decide (access.kind = .fetch)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro ac inside
        simp [dataOnly ac inside]
      have fetched : event.public.fetched =
          (Access.mk .fetch event.pc site.length).addresses := by
        change ((Access.mk .fetch (base + BitVec.ofNat 64 off) width :: accesses).filter
          (fun a => decide (a.kind = .fetch))).flatMap Access.addresses = _
        rw [List.filter_cons_of_pos (by rfl), noFetch, atWidth]
        simp [event, stackEvent, traceMark]
      have first : event.pc ∈ event.public.fetched := by
        rw [fetched]
        apply List.mem_map.mpr
        refine ⟨0, List.mem_range.mpr (site_checked appears).2.1, ?_⟩
        exact BitVec.add_zero event.pc
      refine ⟨.encodeSize, site, form, by simp [allowedRoutine, routine], appears, ?_, ?_, ?_, edge,
        fetched, first, ?_⟩
      · change base + BitVec.ofNat 64 off = _
        rw [atOffset]
      · rwa [atOffset]
      · rw [atWidth, ← len]
        exact h
      · rw [fixed]
        intro impossible
        cases impossible

theorem measure_site_to_size {base : Val} {event : Event} (inner : MeasureEventSite base event) :
    SizeEventSite base event := by
  obtain ⟨site, form, appears, pc, found, decoded, edge, fetched, first, timing⟩ := inner
  exact ⟨.measure, site, form, by simp [allowedRoutine, routine], appears, pc, found, decoded, edge, fetched, first, timing⟩

private theorem prologue_sites (base sp : Val) :
    ∀ event ∈ encodeSizePrologueTrace base sp, SizeEventSite base event := by
  intro event member
  simp only [encodeSizePrologueTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact wrapper_site_spec _ _ (by decide +kernel) _ (by simp)

private theorem status_sites (base sp : Val) :
    ∀ event ∈ encodeSizeStatusTrace base sp, SizeEventSite base event := by
  intro event member
  simp only [encodeSizeStatusTrace, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    exact wrapper_site_spec _ _ (by decide +kernel) _ (by simp)

private theorem add_sites (base sp scratch : Val) :
    ∀ event ∈ encodeSizeAddTrace base sp scratch, SizeEventSite base event := by
  intro event member
  simp only [encodeSizeAddTrace, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;>
    exact wrapper_site_spec _ _ (by decide +kernel) _ (by simp)

private theorem store_sites (base sp output : Val) :
    ∀ event ∈ encodeSizeStoreTrace base sp output, SizeEventSite base event := by
  intro event member
  simp only [encodeSizeStoreTrace, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    exact wrapper_site_spec _ _ (by decide +kernel) _ (by simp)

private theorem return_sites (base sp : Val) :
    ∀ event ∈ encodeSizeReturnTrace base sp, SizeEventSite base event := by
  intro event member
  simp only [encodeSizeReturnTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    exact wrapper_site_spec _ _ (by decide +kernel) _ (by simp)

theorem encode_size_failure_sites (base sp : Val) {event : Event}
    (member : event ∈ encodeSizeStatusTrace base sp ++ encodeSizeReturnTrace base sp) :
    SizeEventSite base event := by
  rcases List.mem_append.mp member with status | returned
  · exact status_sites base sp event status
  · exact return_sites base sp event returned

theorem encode_size_success_sites (base sp scratch output : Val) (root : Nat) {event : Event}
    (member : event ∈ encodeSizeSuccessTrace base sp scratch output root) :
    SizeEventSite base event := by
  unfold encodeSizeSuccessTrace encodeSizeCalculationTrace at member
  rcases List.mem_append.mp member with checked | later
  · exact status_sites base sp event checked
  rcases List.mem_append.mp later with added | after
  · exact add_sites base sp scratch event added
  rcases List.mem_append.mp after with result | returned
  · by_cases overflow : Rlp.Reference.wordLimit ≤ root + 24
    · rw [if_pos overflow] at result
      have eq := List.mem_singleton.mp result
      subst event
      exact wrapper_site_spec _ _ (by decide +kernel) _ (by simp)
    · rw [if_neg overflow] at result
      exact store_sites base sp output event result
  · exact return_sites base sp event returned

theorem encode_size_combined_sites {base sp : Val} {inner suffix : List Event}
    (measure : ∀ e ∈ inner, MeasureEventSite base e)
    (wrap : ∀ e ∈ suffix, SizeEventSite base e) :
    ∀ event ∈ encodeSizePrologueTrace base sp ++ (inner ++ suffix), SizeEventSite base event := by
  intro event member
  rcases List.mem_append.mp member with opened | later
  · exact prologue_sites base sp event opened
  rcases List.mem_append.mp later with inner | returned
  · exact measure_site_to_size (measure event inner)
  · exact wrap event returned

end Rlp.X86_64
