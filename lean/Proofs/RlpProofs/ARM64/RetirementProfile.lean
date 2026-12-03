import RlpProofs.ARM64.Schedule

namespace Rlp.ARM64

/-- Every observed event comes from an actual architecturally retired
instruction at a decoded linked offset. -/
theorem ProtectedPath.event_origin {P : Addr → Prop} {base ret : Addr} {s t : Arm64.State}
    {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base ret s trace t) :
    ∀ event ∈ trace, ∃ off inst,
      off < 2^64 ∧ event.pc = base + BitVec.ofNat 64 off ∧
        imageInstruction off = some inst ∧ instructionClass inst = true := by
  induction path with
  | finish one done =>
    intro event member
    have atThis := List.mem_singleton.mp member
    subst event
    obtain ⟨off, small, pc, exactWord⟩ := one.origin
    exact ⟨off, _, small, pc, exactWord, one.classOK⟩
  | more one continues rest ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨off, small, pc, exactWord⟩ := one.origin
      exact ⟨off, _, small, pc, exactWord, one.classOK⟩
    · exact ih event later

/-- Under the caller's loaded image, the timing classification is the one
for the actual word at every retired instruction address. -/
theorem ProtectedPath.linked_timing {P : Addr → Prop} {base ret : Addr}
    {s t : Arm64.State} {trace : List Rlp.Baseline.Event} (path : ProtectedPath P base ret s trace t)
    (loaded : (program base).CodeLoaded s.mem) : timing s trace := by
  intro event member
  obtain ⟨off, inst, small, pc, exactWord, allowed⟩ := path.event_origin event member
  have actual := fetch_loaded (state := s.setPC event.pc) small exactWord (by exact pc) (by exact loaded)
  change (program base).fetchMem s.mem event.pc = some inst at actual
  simp only [Arm64.Program.fetchMem, program_no_hooks, Option.isSome_none, Bool.false_eq_true,
    if_false] at actual
  by_cases aligned : event.pc.toNat % 4 = 0
  · rw [if_neg (not_not_intro aligned)] at actual
    by_cases ready : s.mem.canExec event.pc 4 = true
    · exact ⟨inst, by simpa [ready] using actual, allowed⟩
    · simp [Bool.eq_false_of_not_eq_true ready] at actual
  · rw [if_pos aligned] at actual
    exact (Option.some_ne_none inst actual.symm).elim

end Rlp.ARM64
