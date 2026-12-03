import RlpProofs.X86_64.EncodeListFit
import RlpProofs.ListHeader

namespace Rlp.X86_64

open X86 Rlp.Reference

def inferListShape (base : Val) (total guess : Nat) : List Event :=
  listCandidateShape base ++
    if guess ≥ 8 then []
    else listFitShape base guess (total-1-guess) ++
      if total-1-guess < 256^guess then []
      else listGuessNextShape base ++ inferListShape base total (guess+1)
termination_by 8-guess
decreasing_by omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The native search consumes exactly the reference width progression.
R8 carries the recovered payload at the actual long-list prefix entry. -/
theorem encode_list_infer
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick total : Nat} (guess : Nat)
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x4fa) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (size : state.regs.get .r9 = BitVec.ofNat 64 total) (width : state.regs.get .rdx = BitVec.ofNat 64 guess)
    (short : 56 < total) (totalFit : total < wordLimit) (positive : 0 < guess) (bound : guess ≤ 8)
    (safe : canonical (base + 0x522) = true) (loopSafe : canonical (base + 0x4fa) = true)
    (fetch : ∀ row ∈ [(0x4fa, 3), (0x4fd, 4), (0x501, 3), (0x504, 4), (0x508, 2),
      (0x50a, 8), (0x512, 3), (0x515, 3), (0x518, 3), (0x51b, 2), (0x51d, 3), (0x520, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (continues : ∀ next nextTick, next.rip = base + 0x522 → next.ms = none → next.mem = state.mem →
      next.regs.get .rdx = BitVec.ofNat 64 (inferLengthWidth total guess) →
      next.regs.get .r8 = BitVec.ofNat 64 (total - 1 - inferLengthWidth total guess) →
      (∀ r, r ≠ .rdx → r ≠ .r8 → r ≠ .rcx → r ≠ .rax → next.regs.get r = state.regs.get r) →
      next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 nextTick next = some (out, tail) ∧
        post out tail) :
    ∃ out lead suffix, lead = (inferListShape base total guess).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 12 * (9 - guess)) 0 tick state =
      some (out, lead ++ suffix) ∧ post out suffix := by
  let mark := stackEvent (state.regs.get .rsp)
  let tailPost := fun (expected : List Event) out trace => ∃ lead suffix,
    lead = expected.map mark ∧ trace = lead ++ suffix ∧ post out suffix
  let candidate := total - 1 - guess
  let rem := 12 * (9 - guess) - 5
  have closure : fuel + rem + 5 = fuel + 12 * (9 - guess) := by simp [rem]; omega
  have candidateFetch : ∀ row ∈ [(0x4fa, 3), (0x4fd, 4), (0x501, 3), (0x504, 4), (0x508, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply fetch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> simp
  let restShape := if guess ≥ 8 then [] else listFitShape base guess candidate ++
    if candidate < 256^guess then [] else listGuessNextShape base ++ inferListShape base total (guess+1)
  let fitRemainder := if candidate < 256^guess then [] else listGuessNextShape base ++ inferListShape base total (guess+1)
  obtain ⟨out, head, tail, _, headShape, run, ending⟩ :=
    encode_list_candidate (fuel := fuel + rem) (tick := tick) (post := tailPost restShape)
      pc live image size width short bound safe candidateFetch (by
        intro after reached running sameMem payload kept df
        have d := (kept .rdx (by decide)).trans width
        have continuationImage : ImageLoaded base after.mem := sameMem.symm ▸ image
        by_cases max : guess = 8
        · rw [if_pos max] at reached
          have final : inferLengthWidth total guess = guess := by
            rw [inferLengthWidth, if_pos (.inl (by omega))]
          obtain ⟨out, tail, actual, fields⟩ := continues after (tick + 5) reached running sameMem
            (final.symm ▸ d) (final.symm ▸ payload) (fun r _ no _ _ => kept r no) df
          exact ⟨out, tail, runUntilReturn_moreFuel _ _ _ actual rem, [], tail,
            by simp [restShape, max], rfl, fields⟩
        · rw [if_neg max] at reached
          have fit : candidate < wordLimit := by have eq : total < 2^64 := totalFit; change candidate < 2^64; omega
          have fitFetch : ∀ row ∈ [(0x50a, 8), (0x512, 3), (0x515, 3), (0x518, 3), (0x51b, 2)],
              allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
            intro row member
            apply fetch
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl <;> simp
          let remFit := rem - 5
          have totalFuel : fuel + remFit + 5 = fuel + rem := by simp [remFit, rem]; omega
          obtain ⟨out, body, rest, _, fitShape, actual, fields⟩ :=
            encode_list_candidate_fit (fuel := fuel + remFit) (tick := tick + 5) (post := tailPost fitRemainder)
              reached running continuationImage d (by omega) payload fit safe fitFetch (by
                intro check afterPC alive mem unaffected direction
                have eqMem : check.mem = state.mem := mem.trans sameMem
                have nextImage : ImageLoaded base check.mem := eqMem.symm ▸ image
                have cWidth := (unaffected .rdx (by decide) (by decide)).trans d
                have cPayload := (unaffected .r8 (by decide) (by decide)).trans payload
                have cOther (r : GPR) (p : r ≠ .r8) (c : r ≠ .rcx) (a : r ≠ .rax) :
                    check.regs.get r = state.regs.get r := (unaffected r c a).trans (kept r p)
                by_cases small : candidate < 256 ^ guess
                · rw [if_pos small] at afterPC
                  have final : inferLengthWidth total guess = guess := by
                    rw [inferLengthWidth, if_pos (.inr small)]
                  obtain ⟨out, tail, run, fields⟩ := continues check (tick + 5 + 5) afterPC alive eqMem
                    (final.symm ▸ cWidth) (final.symm ▸ cPayload)
                    (fun r _ p c a => cOther r p c a) (direction.trans df)
                  exact ⟨out, tail, runUntilReturn_moreFuel _ _ _ run remFit, [], tail, by simp [fitRemainder, small], rfl, fields⟩
                · rw [if_neg small] at afterPC
                  have nextWidth : guess + 1 ≤ 8 := by omega
                  have progress : inferLengthWidth total guess = inferLengthWidth total (guess + 1) := by
                    rw [inferLengthWidth, if_neg (by
                      intro h
                      rcases h with maxWidth | fits
                      · omega
                      · exact small fits)]
                  let recFuel := fuel + 12 * (9 - (guess + 1))
                  have sameFuel : recFuel + 2 = fuel + remFit := by simp [remFit, rem, recFuel]; omega
                  obtain ⟨out, beginTrace, later, _, beginShape, recRun, recFields⟩ :=
                    encode_list_guess_next (post := tailPost (inferListShape base total (guess+1))) (fuel := recFuel) (tick := tick + 5 + 5)
                      afterPC alive nextImage loopSafe (fetch (0x51d, 3) (by simp))
                      (fetch (0x520, 2) (by simp)) (by
                        intro next target ok mem unchangedWidth unchanged otherDF
                        have allMem : next.mem = state.mem := mem.trans eqMem
                        have newWidth : next.regs.get .rdx = BitVec.ofNat 64 (guess + 1) := by
                          rw [unchangedWidth, cWidth, BitVec.ofNat_add]
                          rfl
                        have newSize : next.regs.get .r9 = BitVec.ofNat 64 total :=
                          (unchanged .r9 (by decide)).trans ((cOther .r9 (by decide) (by decide) (by decide)).trans size)
                        obtain ⟨out, lead, suffix, shape, execute, fields⟩ :=
                          encode_list_infer (guess + 1) (fuel := fuel) (tick := tick + 5 + 5 + 2) (post := post)
                            target ok (allMem.symm ▸ image) newSize newWidth short totalFit (by omega) nextWidth
                            safe loopSafe fetch (by
                              intro final time exit living memory widened value keep orientation
                              rw [← progress] at widened value
                              exact continues final time exit living (memory.trans allMem) widened value
                                (fun r d p c a => (keep r d p c a).trans ((unchanged r d).trans (cOther r p c a)))
                                (orientation.trans (otherDF.trans (direction.trans df))))
                        have stack := (unchanged .rsp (by decide)).trans (cOther .rsp (by decide) (by decide) (by decide))
                        rw [stack] at shape
                        exact ⟨out, lead ++ suffix, execute, lead, suffix, shape, rfl, fields⟩)
                  rw [sameFuel] at recRun
                  obtain ⟨lead, suffix, shape, observed, fields⟩ := recFields
                  rw [cOther .rsp (by decide) (by decide) (by decide)] at beginShape
                  exact ⟨out, beginTrace ++ later, recRun, beginTrace ++ lead, suffix,
                    by dsimp only [fitRemainder]; rw [if_neg small, List.map_append, beginShape, shape],
                    by rw [observed, List.append_assoc], fields⟩)
          rw [totalFuel] at actual
          obtain ⟨lead, suffix, shape, observed, data⟩ := fields
          rw [kept .rsp (by decide)] at fitShape
          exact ⟨out, body ++ rest, actual, body ++ lead, suffix,
            by dsimp only [restShape]; rw [if_neg (by omega : ¬ guess ≥ 8), List.map_append, fitShape, shape],
            by rw [observed, List.append_assoc], data⟩)
  rw [closure] at run
  obtain ⟨lead, suffix, shape, seen, fields⟩ := ending
  have exactShape : head ++ lead = (inferListShape base total guess).map mark := by
    rw [headShape, shape]
    conv =>
      rhs
      rw [inferListShape, List.map_append]
  exact ⟨out, head ++ lead, suffix, exactShape, by simpa only [seen, List.append_assoc] using run, fields⟩
termination_by 8 - guess
decreasing_by omega

end Rlp.X86_64
