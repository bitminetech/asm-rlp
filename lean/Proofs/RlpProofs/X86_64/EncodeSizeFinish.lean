import RlpProofs.X86_64.EncodeSizeAfterMeasure

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

def EncodeSizeFinished (place : Placement) (before measured : Cpu) (root : Nat) (out : Cpu) : Prop :=
  out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
  out.regs.get .rbp = before.regs.get .rbp ∧ out.regs.get .rbx = before.regs.get .rbx ∧
  out.ms = none ∧ out.flags.df = measured.flags.df ∧
  (∀ r ∈ calleeSaved, r ≠ .rbp → r ≠ .rbx → out.regs.get r = measured.regs.get r) ∧
  (if wordLimit ≤ root + 24 then
    out.regs.get .rax = 7 ∧ out.mem = measured.mem
   else out.regs.get .rax = 0 ∧
    out.mem = measured.mem.writeSize .q (measured.regs.get .rbp) (BitVec.ofNat 64 (root + 24)))

def encodeSizeCalculationTrace (base sp output : Val) (root : Nat) : List Event :=
  (if wordLimit ≤ root + 24 then [encodeSizeOverflowEvent base sp] else encodeSizeStoreTrace base sp output) ++
    encodeSizeReturnTrace base sp

def encodeSizeSuccessTrace (base sp scratch output : Val) (root : Nat) : List Event :=
  encodeSizeStatusTrace base sp ++
    (encodeSizeAddTrace base sp scratch ++ encodeSizeCalculationTrace base sp output root)

private theorem callee_preserved_other {r : GPR} (member : r ∈ calleeSaved) :
    r ≠ .rsp ∧ r ≠ .rcx ∧ r ≠ .rax := by
  simp [calleeSaved] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- On successful measurement, execute the actual size calculation and its
two exits, returning the exact output word or the native overflow status. -/
theorem encode_size_after_success
    {call : Call} {place : Placement} {authority : Authority} {before measured : Cpu}
    {root : Nat} (tick : Nat) (entry : Entry target .encodeSize call place authority before)
    (pc : measured.rip = place.code.base + 0x371) (live : measured.ms = none)
    (loaded : ImageLoaded place.code.base measured.mem) (success : measured.regs.get .rax = 0)
    (rootWord : WordAt measured.mem.read (measured.regs.get .rbx) 8 root)
    (stack : measured.regs.get .rsp = before.regs.get .rsp - 24)
    (saved : ∀ a, place.stack.Contains a →
      measured.mem.read a = (encodeSizeSavedMemory place before).read a)
    (rootRead : permits authority ⟨.read, measured.regs.get .rbx + 8, 8⟩ = true)
    (outputWrite : permits authority ⟨.write, measured.regs.get .rbp, 8⟩ = true)
    (outputCode : ∀ i < 8, ¬ place.code.Contains (measured.regs.get .rbp + BitVec.ofNat 64 i))
    (outputStack : ∀ i < 8, ¬ place.stack.Contains (measured.regs.get .rbp + BitVec.ofNat 64 i)) :
    ∃ out trace, runUntilReturn place.code.base (permits authority) sequential 11 0 tick measured =
      some (out, trace) ∧ EncodeSizeFinished place before measured root out ∧
      trace = encodeSizeSuccessTrace place.code.base (before.regs.get .rsp - 24)
        (measured.regs.get .rbx) (measured.regs.get .rbp) root := by
  let sp := before.regs.get .rsp - 24
  let post := fun out : Cpu => fun _ : List Event => EncodeSizeFinished place before measured root out
  let calcTrace := encodeSizeCalculationTrace place.code.base sp (measured.regs.get .rbp) root
  let afterStatus := fun out trace => post out trace ∧
    trace = encodeSizeAddTrace place.code.base sp (measured.regs.get .rbx) ++ calcTrace
  let afterAdd := fun out trace => post out trace ∧ trace = calcTrace
  let afterStore := fun out trace => post out trace ∧ trace = encodeSizeReturnTrace place.code.base sp
  have stopCanonical := encode_size_fixed_pc entry (offset := 0x38b) (by decide +kernel)
  obtain ⟨out, checked, following, _, whole, fields, observedStatus⟩ :=
    encode_size_check_status (post := afterStatus) (fuel := 9) (tick := tick) pc loaded live stopCanonical
      (encode_size_fetch entry (off := 0x371) (by decide +kernel))
      (encode_size_fetch entry (off := 0x374) (by decide +kernel))
      (by
        intro next nextPC nextLive nextMem nextRegs nextDF
        rw [if_pos success] at nextPC
        obtain ⟨out, added, remainder, _, body, fields, observedAdd⟩ :=
          encode_size_add_header (post := afterAdd) (fuel := 6) (tick := tick + 2)
            nextPC (nextMem.symm ▸ loaded) nextLive (by rwa [nextMem, nextRegs])
            (encode_size_fixed_pc entry (offset := 0x386) (by decide +kernel))
            (encode_size_fetch entry (off := 0x376) (by decide +kernel))
            (encode_size_fetch entry (off := 0x37a) (by decide +kernel))
            (encode_size_fetch entry (off := 0x37e) (by decide +kernel))
            (by rwa [nextRegs])
            (by
              intro ready readyPC readyLive readyMem sum readyRegs readyDF
              have rsp : ready.regs.get .rsp = measured.regs.get .rsp := (readyRegs .rsp (by decide)).trans (congrArg (Regs.get · .rsp) nextRegs)
              have rax : ready.regs.get .rax = measured.regs.get .rax := (readyRegs .rax (by decide)).trans (congrArg (Regs.get · .rax) nextRegs)
              have rbp : ready.regs.get .rbp = measured.regs.get .rbp := (readyRegs .rbp (by decide)).trans (congrArg (Regs.get · .rbp) nextRegs)
              have mem := readyMem.trans nextMem
              have df := readyDF.trans nextDF
              have loadedReady : ImageLoaded place.code.base ready.mem := mem.symm ▸ loaded
              have abi (r : GPR) (member : r ∈ calleeSaved) :
                  ready.regs.get r = measured.regs.get r :=
                (readyRegs r (callee_preserved_other member).2.1).trans
                  (congrArg (Regs.get · r) nextRegs)
              by_cases overflow : wordLimit ≤ root + 24
              · rw [if_pos overflow] at readyPC
                let tagged : Cpu := {ready with regs := ready.regs.set .rax 7, rip := place.code.base + 0x38b}
                have step := encode_size_set_overflow readyPC loadedReady readyLive
                  (encode_size_fetch entry (off := 0x386) (by decide +kernel))
                obtain ⟨out, trace, returned, rip, sp, p, b, sameMem, living, direction, _, sameRegs, observedReturn⟩ :=
                  encode_size_return_from_saved entry ((tick + 2 + 3) + 1) (state := tagged)
                    rfl loadedReady readyLive
                    (by
                      change (ready.regs.set .rax 7).get .rsp = _
                      rw [Regs.get_set_ne _ _ _ _ (by decide), rsp, stack])
                    (by
                      change ∀ a, place.stack.Contains a → ready.mem.read a = _
                      rw [mem]
                      exact saved)
                have run := runUntilReturn_prepend step (.inl (by decide)) returned
                refine ⟨out, _, runUntilReturn_moreFuel _ _ _ run 1, ?_, ?_⟩
                · refine ⟨rip, sp, p, b, living, direction.trans df, ?_, ?_⟩
                  · intro r member rp rb
                    obtain ⟨rs, _, ra⟩ := callee_preserved_other member
                    rw [sameRegs r rs rp rb]
                    change (ready.regs.set .rax 7).get r = _
                    rw [Regs.get_set_ne _ _ _ _ (Ne.symm ra), abi r member]
                  · rw [if_pos overflow]
                    exact ⟨(sameRegs .rax (by decide) (by decide) (by decide)).trans
                      (Regs.get_set_same ready.regs .rax 7), sameMem.trans mem⟩
                · change encodeSizeOverflowEvent place.code.base (ready.regs.get .rsp) :: trace = _
                  rw [rsp, stack, observedReturn]
                  unfold calcTrace encodeSizeCalculationTrace
                  rw [if_pos overflow]
                  rfl
              · rw [if_neg overflow] at readyPC
                obtain ⟨out, start, tail, _, stored, result, observedStore⟩ :=
                  encode_size_store_result (post := afterStore) (fuel := 4) (tick := tick + 2 + 3)
                    readyPC loadedReady readyLive entry.2.2.1.1 entry.2.2.2.2.codeSize stopCanonical
                    (encode_size_fetch entry (off := 0x380) (by decide +kernel))
                    (encode_size_fetch entry (off := 0x384) (by decide +kernel))
                    (by rwa [rbp]) (by rwa [rbp])
                    (by
                      intro stored pc live patched regs flags loaded
                      have patch : stored.mem = measured.mem.writeSize .q (measured.regs.get .rbp)
                          (BitVec.ofNat 64 (root + 24)) := by
                        rw [patched, mem, rbp, sum]
                      have slots (a : Val) (inStack : place.stack.Contains a) :
                          stored.mem.read a = (encodeSizeSavedMemory place before).read a := by
                        rw [patch]
                        refine Eq.trans ?_ (saved a inStack)
                        apply writeN_frame
                        intro lane bounded eq
                        exact outputStack lane bounded (eq.symm ▸ inStack)
                      obtain ⟨out, tail, run, rip, sp, p, b, sameMem, living, direction, _, sameRegs, observedReturn⟩ :=
                        encode_size_return_from_saved entry ((tick + 2 + 3) + 2) pc loaded live
                          (by rw [regs, rsp, stack]) slots
                      refine ⟨out, tail, run, ?_, observedReturn⟩
                      refine ⟨rip, sp, p, b, living, ?_, ?_, ?_⟩
                      · rw [direction, flags, df]
                      · intro r member rp rb
                        rw [sameRegs r (callee_preserved_other member).1 rp rb, regs, abi r member]
                      · rw [if_neg overflow]
                        exact ⟨by rw [sameRegs .rax (by decide) (by decide) (by decide), regs, rax, success],
                          sameMem.trans patch⟩)
                refine ⟨out, start ++ tail, stored, result.1, ?_⟩
                rw [observedStore, rsp, stack, rbp, result.2]
                unfold calcTrace encodeSizeCalculationTrace
                rw [if_neg overflow])
        refine ⟨out, added ++ remainder, body, fields.1, ?_⟩
        rw [observedAdd, fields.2, nextRegs, stack])
  refine ⟨out, checked ++ following, whole, fields.1, ?_⟩
  rw [observedStatus, stack, fields.2]
  rfl

end Rlp.X86_64
