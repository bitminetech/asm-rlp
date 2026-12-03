import RlpProofs.ARM64.MeasureFrameClass
import RlpProofs.ARM64.MeasurePath

namespace Rlp.ARM64

open Crypto.ARM64.Imported

def measureOffsets : List Nat := (List.range 66).map (0x240 + 4 * ·)

private def successor (offset : Nat) (disp : Addr) : Nat :=
  (BitVec.ofNat 64 offset + disp).toNat

private def nextInMeasure (off : Nat) (disp : Addr) : Bool :=
  measureOffsets.contains (successor off disp)

private def flowClass (offset : Nat) : Arm64.Instr → Bool
  | .b disp => nextInMeasure offset disp
  | .bCond _ disp | .cbz _ _ _ disp => nextInMeasure offset disp && nextInMeasure offset 4
  | .ret reg => decide (reg = .x30)
  | _ => nextInMeasure offset 4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem image_measure_profile :
    measureOffsets.all (fun off => ((imageInstruction off).map
      (fun instr => measureFrameClass instr && flowClass off instr)).getD false) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem image_measure_classes :
    measureOffsets.all (fun off => ((imageInstruction off).map instructionClass).getD false) = true := by
  decide +kernel

private theorem measures_site {off : Nat} (inside : off ∈ measureOffsets) :
    0x240 ≤ off ∧ off < 0x348 ∧ off < 2 ^ 64 := by
  obtain ⟨i, h, rfl⟩ := List.mem_map.mp inside
  have := List.mem_range.mp h
  omega

private theorem from_image {off : Nat} {inst : Arm64.Instr}
    (inside : off ∈ measureOffsets) (decoded : imageInstruction off = some inst) :
    measureFrameClass inst = true ∧ flowClass off inst = true := by
  have ok := List.all_eq_true.mp image_measure_profile off inside
  simpa [decoded] using ok

private theorem nonvolatile_link {s t : Arm64.State} (cpu : nonvolatile t = nonvolatile s) :
    t.readReg64 .x30 = s.readReg64 .x30 :=
  congrFun cpu ⟨12, by decide⟩

private theorem retire_evaluates {P : Addr → Prop} {base : Addr} {s t : Arm64.State}
    {inst : Arm64.Instr} (step : ProtectedRetirement P base s inst t) :
    t = (program base).evalInst inst s := by
  obtain ⟨fetched, actual, _⟩ := retire_sound step.retired
  cases actual with
  | exec _ decoded => rw [Option.some.inj (decoded.symm.trans fetched)]
  | halt_unmapped _ none _ => simp [none] at fetched
  | extern _ hook _ _ => simp [program_no_hooks] at hook
  | extern_fault _ hook _ => simp [program_no_hooks] at hook

private theorem origin_unique {base pc : Addr} {off actual : Nat}
    (first : pc = base + BitVec.ofNat 64 off) (second : pc = base + BitVec.ofNat 64 actual)
    (fits : off < 2 ^ 64) (actualFits : actual < 2 ^ 64) :
    off = actual := by
  have sum : base + BitVec.ofNat 64 off = base + BitVec.ofNat 64 actual := first.symm.trans second
  have eq : BitVec.ofNat 64 off = BitVec.ofNat 64 actual := by
    have removed := congrArg (· - base) sum
    change base + BitVec.ofNat 64 off - base = base + BitVec.ofNat 64 actual - base at removed
    simpa only [BitVec.add_comm base, BitVec.add_sub_cancel] using removed
  have values := congrArg BitVec.toNat eq
  change off % (2 ^ 64) = actual % (2 ^ 64) at values
  rwa [Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt actualFits] at values

private theorem at_successor {base pc next : Addr} {off : Nat} {disp : Addr}
    (placed : pc = base + BitVec.ofNat 64 off) (stepped : next = pc + disp)
    (valid : nextInMeasure off disp = true) :
    ∃ target ∈ measureOffsets, next = base + BitVec.ofNat 64 target := by
  refine ⟨successor off disp, List.contains_iff_mem.mp valid, ?_⟩
  rw [stepped, placed, BitVec.add_assoc, successor, BitVec.ofNat_toNat]
  simp

@[local simp] private theorem pc_write (s : Arm64.State) (w : Arm64.Width) (dest : Arm64.Reg) (v : Addr) :
    (s.writeReg w dest v).pc = s.pc := by cases w <;> cases dest <;> rfl

@[local simp] private theorem pc_flags (s : Arm64.State) (p : Arm64.PState) :
    (s.setPState p).pc = s.pc := by cases s; rfl

@[local simp] private theorem pc_advance (s : Arm64.State) :
    s.advancePC.pc = s.pc + 4 := by cases s; rfl

set_option maxHeartbeats 4500000 in
private theorem measure_next {inst : Arm64.Instr} {off : Nat} {s : Arm64.State} {base link : Addr}
    (atSite : s.pc = base + BitVec.ofNat 64 off) (same : s.readReg64 .x30 = link)
    (frame : measureFrameClass inst = true) (flow : flowClass off inst = true) :
    let t := (program base).evalInst inst s
    t.status = .Running →
    returnsTo inst t link = false →
    ∃ target ∈ measureOffsets, t.pc = base + BitVec.ofNat 64 target := by
  dsimp only
  intro active continues
  cases inst <;> simp only [measureFrameClass, Bool.false_eq_true, Bool.and_eq_true] at frame
  case b disp =>
    exact at_successor atSite rfl flow
  case bCond cond disp =>
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
    simp only [flowClass, Bool.and_eq_true] at flow
    split
    · exact at_successor atSite rfl flow.1
    · exact at_successor atSite rfl flow.2
  case cbz w nz rt disp =>
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
    simp only [flowClass, Bool.and_eq_true] at flow
    split <;> split <;> first
    | exact at_successor atSite rfl flow.1
    | exact at_successor atSite rfl flow.2
  case ret reg =>
    have eq : reg = .x30 := by simpa [flowClass] using flow
    subst reg
    simp [returnsTo, Arm64.Program.evalInst, Arm64.execInstWithSvc, same, Arm64.State.setPC] at continues
  case ldr w size signed dst mode =>
    apply at_successor atSite _ flow
    have clean := mode_noWriteback s frame.2
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, clean] at active ⊢
    split
    · rename_i bad
      rw [if_pos bad] at active
      cases active
    · rename_i aligned
      rw [if_neg aligned] at active
      split
      · rename_i fault
        rw [if_pos fault] at active
        cases active
      · simp
  case ldp w signed dst other mode =>
    apply at_successor atSite _ flow
    have clean := mode_noWriteback s frame.2
    cases signed <;> cases w <;>
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdp, clean,
        Bool.false_eq_true, if_false, if_true] at active ⊢ <;>
      split
    all_goals
      rename_i aligned
      first
      | (rw [if_pos aligned] at active; cases active)
      | (rw [if_neg aligned] at active
         split
         · rename_i fault
           rw [if_pos fault] at active
           cases active
         · simp)
  case str size src mode =>
    apply at_successor atSite _ flow
    have clean := mode_noWriteback s frame.2
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execStr, clean] at active ⊢
    split
    · rename_i bad
      rw [if_pos bad] at active
      cases active
    · rename_i aligned
      rw [if_neg aligned] at active
      split
      · rename_i fault
        rw [if_pos fault] at active
        cases active
      · rfl
  all_goals
    apply at_successor atSite _ flow
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.execAddSubImm, Arm64.execAddSubShift, Arm64.execLogicalShift]
    try (split <;> simp)

theorem protected_measure_step {P : Addr → Prop} {base link : Addr} {s t : Arm64.State}
    {inst : Arm64.Instr} {off : Nat}
    (inside : off ∈ measureOffsets) (site : s.pc = base + BitVec.ofNat 64 off)
    (sameLink : s.readReg64 .x30 = link) (one : ProtectedRetirement P base s inst t) :
    imageInstruction off = some inst ∧ nonvolatile t = nonvolatile s ∧ t.vregs = s.vregs ∧ t.sp = s.sp ∧
    (returnsTo inst t link = false → ∃ next ∈ measureOffsets, t.pc = base + BitVec.ofNat 64 next) := by
  obtain ⟨actual, bound, actualPc, decoded⟩ := one.origin
  have same := origin_unique site actualPc (measures_site inside).2.2 bound
  subst actual
  obtain ⟨frame, flow⟩ := from_image inside decoded
  have acted := retire_evaluates one
  have live := (retire_sound one.retired).2.2
  rw [acted] at live ⊢
  have regs := measure_frame_class_preserves frame base s
  exact ⟨decoded, regs.1, regs.2.1, regs.2.2, measure_next site sameLink frame flow live⟩

/-- A protected execution starting at a measurement site stays in the linked
measure routine until its caller return and preserves the ABI register frame. -/
theorem protected_measure_path_frame {P : Addr → Prop} {base link : Addr} {s t : Arm64.State}
    {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base link s trace t)
    {off : Nat} (inside : off ∈ measureOffsets) (site : s.pc = base + BitVec.ofNat 64 off)
    (sameLink : s.readReg64 .x30 = link) :
    nonvolatile t = nonvolatile s ∧ t.vregs = s.vregs ∧
      (∀ e ∈ trace, ∃ atOff ∈ measureOffsets, e.pc = base + BitVec.ofNat 64 atOff ∧
        e.fetched = measureByteRange e.pc 4 ∧ e.sp = s.sp) := by
  induction path generalizing off with
  | finish one _ =>
    obtain ⟨_, nv, vec, _, _⟩ := protected_measure_step inside site sameLink one
    refine ⟨nv, vec, ?_⟩
    intro e member
    have eq := List.mem_singleton.mp member
    exact ⟨off, inside, by rw [eq]; exact site, by rw [eq]; rfl, by rw [eq]; rfl⟩
  | more one continues _ ih =>
    obtain ⟨_, nv, vec, sp, next⟩ := protected_measure_step inside site sameLink one
    obtain ⟨atOff, bounded, correct⟩ := next continues
    obtain ⟨nv', vec', all⟩ := ih bounded correct ((nonvolatile_link nv).trans sameLink)
    refine ⟨nv'.trans nv, vec'.trans vec, ?_⟩
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨off, inside, site, rfl, rfl⟩
    · obtain ⟨off, valid, site, fetch, stack⟩ := all e later
      exact ⟨off, valid, site, fetch, stack.trans sp⟩

theorem protected_measure_path_unwritten_cell {P : Addr → Prop} {base link : Addr} {s t : Arm64.State}
    {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base link s trace t)
    {off : Nat} (inside : off ∈ measureOffsets) (site : s.pc = base + BitVec.ofNat 64 off)
    (sameLink : s.readReg64 .x30 = link) (address : Addr) (noWrite : address ∉ trace.flatMap (·.writes)) :
    t.mem.cells address = s.mem.cells address := by
  induction path generalizing off with
  | finish one _ =>
    obtain ⟨decoded, _, _, _, _⟩ := protected_measure_step inside site sameLink one
    have kept := (from_image inside decoded).1
    rw [retire_evaluates one]
    exact measure_frame_class_unwritten_cell kept base _ address (by simpa using noWrite)
  | more one continues _ ih =>
    obtain ⟨decoded, regs, _, _, next⟩ := protected_measure_step inside site sameLink one
    obtain ⟨target, inTarget, targetSite⟩ := next continues
    have kept := (from_image inside decoded).1
    have here : address ∉ _ := fun h => noWrite (List.mem_append.mpr (Or.inl h))
    have later : address ∉ _ := fun h => noWrite (List.mem_append.mpr (Or.inr h))
    exact (ih inTarget targetSite ((nonvolatile_link regs).trans sameLink) later).trans
      (by rw [retire_evaluates one]; exact measure_frame_class_unwritten_cell kept base _ address here)

theorem protected_measure_path_unwritten {P : Addr → Prop} {base link : Addr} {s t : Arm64.State}
    {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base link s trace t)
    {off : Nat} (inside : off ∈ measureOffsets) (site : s.pc = base + BitVec.ofNat 64 off)
    (sameLink : s.readReg64 .x30 = link) (address : Addr) (noWrite : address ∉ trace.flatMap (·.writes)) :
    t.mem.read8 address = s.mem.read8 address := by
  simp only [Arm64.Memory.read8, protected_measure_path_unwritten_cell path inside site sameLink address noWrite]

theorem protected_measure_path_readable {P : Addr → Prop} {base link : Addr} {s t : Arm64.State}
    {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base link s trace t)
    {off : Nat} (inside : off ∈ measureOffsets) (site : s.pc = base + BitVec.ofNat 64 off)
    (sameLink : s.readReg64 .x30 = link) (address : Addr) (count : Nat)
    (readable : s.mem.canRead address count = true) :
    t.mem.canRead address count = true := by
  induction path generalizing off with
  | finish one _ =>
    obtain ⟨decoded, _, _, _, _⟩ := protected_measure_step inside site sameLink one
    rw [retire_evaluates one]
    exact measure_frame_class_readable (from_image inside decoded).1 base _ address count readable
  | more one continues _ ih =>
    obtain ⟨decoded, regs, _, _, next⟩ := protected_measure_step inside site sameLink one
    obtain ⟨target, inTarget, targetSite⟩ := next continues
    apply ih inTarget targetSite ((nonvolatile_link regs).trans sameLink)
    rw [retire_evaluates one]
    exact measure_frame_class_readable (from_image inside decoded).1 base _ address count readable

set_option maxRecDepth 16384 in
theorem protected_measure_path_profile {P : Addr → Prop} {base link : Addr} {s t : Arm64.State}
    {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base link s trace t)
    (loaded : (program base).CodeLoaded s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 0x240) (saved : s.readReg64 .x30 = link) :
    nonvolatile t = nonvolatile s ∧ t.vregs = s.vregs ∧
      callsAndEffects .measure s trace ∧ timing s trace := by
  obtain ⟨nv, vec, events⟩ := protected_measure_path_frame path (by decide : 0x240 ∈ measureOffsets) pc saved
  refine ⟨nv, vec, ?_, ?_⟩
  · intro e member
    obtain ⟨off, inside, eventPC, _, _⟩ := events e member
    have bounds := measures_site inside
    change (0x240 ≤ (e.pc - (s.pc - BitVec.ofNat 64 0x240)).toNat ∧
      (e.pc - (s.pc - BitVec.ofNat 64 0x240)).toNat < 0x348) ∨ _
    rw [pc, BitVec.add_sub_cancel, eventPC, BitVec.add_comm base, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounds.2.2]
    exact Or.inl ⟨bounds.1, bounds.2.1⟩
  · intro e member
    obtain ⟨off, inside, eventPC, _, _⟩ := events e member
    have applies := List.all_eq_true.mp image_measure_profile off inside
    cases decoded : imageInstruction off with
    | none => simp [decoded] at applies
    | some inst =>
      have architectural := fetch_loaded (state := s.setPC e.pc) (measures_site inside).2.2 decoded
        (by exact eventPC) (by exact loaded)
      change (program base).fetchMem s.mem e.pc = some inst at architectural
      have allowed : instructionClass inst = true := by
        -- The linked class whitelist covers each measurement instruction.
        have memberClass := (List.all_eq_true.mp image_measure_classes) off inside
        simpa [decoded] using memberClass
      simp only [Arm64.Program.fetchMem, program_no_hooks, Option.isSome_none, Bool.false_eq_true,
        if_false] at architectural
      by_cases aligned : e.pc.toNat % 4 = 0
      · rw [if_neg (not_not_intro aligned)] at architectural
        by_cases ready : s.mem.canExec e.pc 4 = true
        · exact ⟨inst, by simpa [ready] using architectural, allowed⟩
        · simp [Bool.eq_false_of_not_eq_true ready] at architectural
      · rw [if_pos aligned] at architectural
        exact (Option.some_ne_none inst architectural.symm).elim

/-- The measure leaf has no internal calls. In a wrapper, its return to a
different address is therefore a protected prefix of the wrapper's run. -/
theorem protected_measure_call_return {P : Addr → Prop} {base callee caller : Addr}
    {s t : Arm64.State} {trace : List Rlp.Baseline.Event}
    (path : ProtectedPath P base callee s trace t)
    {off : Nat} (inside : off ∈ measureOffsets) (site : s.pc = base + BitVec.ofNat 64 off)
    (sameLink : s.readReg64 .x30 = callee) (different : callee ≠ caller) :
    ProtectedPrefix P base caller s trace t := by
  induction path generalizing off with
  | @finish s inst next one done =>
    have continuing : returnsTo inst next caller = false := by
      cases inst <;> simp [returnsTo] at done ⊢
      exact fun equal => different (done.symm.trans equal)
    exact .next one continuing (.empty _)
  | @more s inst next trace final one prior rest ih =>
    obtain ⟨decoded, nv, _, _, nextSite⟩ := protected_measure_step inside site sameLink one
    have continuing : returnsTo inst next caller = false := by
      cases inst <;> try rfl
      case ret reg =>
        have safe := (from_image inside decoded).2
        have x30 : reg = .x30 := by simpa [flowClass] using safe
        subst reg
        have expected := retire_evaluates one
        simp [returnsTo, expected, Arm64.Program.evalInst, Arm64.execInstWithSvc,
          Arm64.State.setPC, sameLink] at prior
    obtain ⟨offset, valid, placed⟩ := nextSite prior
    exact .next one continuing (ih valid placed ((nonvolatile_link nv).trans sameLink))


end Rlp.ARM64
