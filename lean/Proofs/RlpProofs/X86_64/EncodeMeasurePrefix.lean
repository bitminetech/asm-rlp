import RlpProofs.X86_64.EncodeBorrow
import RlpProofs.EncodeStream

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

structure EncodeMeasured (place : Placement) (before measured : Cpu)
    (items data scratch output : Region) (itemOffset dataOffset : Nat) (records : Array Record) (bytes : ByteArray) : Prop where
  result : (Call.measure items data scratch itemOffset dataOffset records bytes).resultAt
    (memory measured) (status measured)
  pc : measured.rip = place.code.base + 0x3bf
  stack : measured.regs.get .rsp = before.regs.get .rsp - 56
  live : measured.ms = none
  direction : measured.flags.df = before.flags.df
  itemsArg : measured.regs.get .r12 = items.base
  dataArg : measured.regs.get .rbx = data.base
  scratchArg : measured.regs.get .rbp = scratch.base
  outputArg : measured.regs.get .r13 = output.base
  frame : ∀ a, ¬ scratch.Contains a →
    measured.mem.read a = (encodeMeasureReady place.code.base before).mem.read a
  scratchWords : MeasuredSuffix measured.mem scratch (lengths records bytes)
    (measureCallCutoff records bytes scratch.bytes)
  scratchFrame : ∀ a, ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
    records.size a → measured.mem.read a = (encodeMeasureReady place.code.base before).mem.read a

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- Compose the real encoder prologue with the native measurement proof.
The attached executor resumes at the encoder's actual pushed return link. -/
theorem encode_attach_measure
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu} {fuel : Nat}
    {post : Cpu → List Event → Prop}
    (entry : Entry target .encode
      (.encode items data scratch output itemOffset dataOffset records bytes) place authority before)
    (suffix : ∀ measured trace,
      EncodeMeasured place before measured items data scratch output itemOffset dataOffset records bytes →
      TraceInitialized (entryReadable (.measure items data scratch itemOffset dataOffset records bytes)
        (encodeMeasurePlace place)) (fun _ => False) trace →
      (∀ e ∈ trace, MeasureEventSite place.code.base e) →
      traceShape trace = measureCallShape place.code.base items.base data.base scratch.base
        place.stack.base itemOffset dataOffset scratch.bytes records bytes →
      (∀ e ∈ trace, e.sp = place.stack.base) →
      ∃ out tail, runUntilReturn place.code.base (permits authority) sequential fuel 0
        (12 + trace.length) measured = some (out, tail) ∧ post out (trace ++ tail)) :
    ∃ out saves setup rest, saves = encodeSaveTrace place.code.base (before.regs.get .rsp) ∧
      setup = encodeSetupTrace place.code.base (before.regs.get .rsp) ∧
      runUntilReturn place.code.base (permits authority) sequential
        (measureFragmentBudget records + fuel + 6 + 6) 0 0 before =
          some (out, saves ++ (setup ++ rest)) ∧ post out rest ∧
      (∀ e ∈ saves ++ (setup ++ rest), EncoderEventSite place.code.base e) := by
  let base := place.code.base
  have native := entry.2.2.2.2
  have args : before.regs.get .rdi = items.base ∧ before.regs.get .rsi = data.base ∧
      before.regs.get .rdx = scratch.base ∧ before.regs.get .rcx = output.base := by
    simpa [Call.argumentPointers] using native.arguments
  let ready := encodeMeasureReady base before
  let restPost := fun out events => post out events ∧ ∀ e ∈ events, EncoderEventSite base e
  let tailPost := fun out tail => ∃ lead after,
    lead = encodeSetupTrace base (before.regs.get .rsp) ∧ tail = lead ++ after ∧ post out after ∧ ∀ e ∈ tail, EncoderEventSite base e
  obtain ⟨out, saved, afterSave, nsave, saveSites, run, fields⟩ :=
    encode_save_block (post := tailPost) (fuel := measureFragmentBudget records + fuel + 6)
      (depth := 0) (tick := 0) entry (fun loaded => by
        obtain ⟨out, setup, rest, nsetup, prepSites, run, ending⟩ :=
          encode_prepare_measure (post := restPost) (fuel := measureFragmentBudget records + fuel)
            (tick := 6) entry loaded (by
              intro readyCode
              have inner := encode_measure_core_entry entry readyCode
              obtain ⟨measured, trace, run, result, pc, stack, live, df, abi, frame, _, shape, sameSP,
                  words, precise, init, sites⟩ := measure_fragment inner
              have copies := encode_ready_copies base before
              have atStack : measured.regs.get .rsp = before.regs.get .rsp - 56 := by
                simp only [stack, encode_ready_rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
                exact congrArg (before.regs.get .rsp + ·) (show -(64 : Val) + 8 = -56 by decide +kernel)
              have measuredFields : EncodeMeasured place before measured items data scratch output itemOffset dataOffset
                  records bytes :=
                ⟨result, pc, atStack, live, df.trans (encode_ready_df base before),
                  (abi .r12 (by simp [calleeSaved])).trans (copies.1.trans args.1),
                  (abi .rbx (by simp [calleeSaved])).trans (copies.2.1.trans args.2.1),
                  (abi .rbp (by simp [calleeSaved])).trans (copies.2.2.1.trans args.2.2.1),
                  (abi .r13 (by simp [calleeSaved])).trans (copies.2.2.2.trans args.2.2.2),
                  frame, words, precise⟩
              have sp := encode_measure_ready_stack entry
              rw [sp] at shape
              obtain ⟨out, tail, later, fields⟩ :=
                suffix measured trace measuredFields init sites shape (fun e member => (sameSP e member).trans sp)
              have shifted := (runUntilReturn_sequential_tick base (permits authority)
                (measureFragmentBudget records) 0 12 0 ready).trans run
              have start : (measured.rip-base).toNat ∈ encoderSuffixStarts := by
                rw [measuredFields.pc]
                change (base + 0x3bf - base).toNat ∈ _
                rw [BitVec.add_comm base, BitVec.add_sub_cancel]
                decide +kernel
              have last := encode_suffix_sites start later
              refine ⟨out, trace ++ tail, runUntilReturn_attach shifted later, fields, ?_⟩
              intro e member
              rcases List.mem_append.mp member with seen | seen
              · obtain ⟨site, form, inMeasure, pc, locate, decoded, edge, fetched, first, timing⟩ := sites e seen
                exact ⟨.measure, site, form, .inr ⟨.inr rfl, rfl⟩, inMeasure, locate, decoded,
                  edge, pc, fetched, first, timing⟩
              · exact last e seen)
        refine ⟨out, setup ++ rest, run, setup, rest, nsetup, rfl, ending.1, ?_⟩
        intro event member
        exact (List.mem_append.mp member).elim (prepSites event) (ending.2 event))
  obtain ⟨setup, rest, nsetup, rfl, finish, otherSites⟩ := fields
  refine ⟨out, saved, setup, rest, nsave, nsetup, run, finish, ?_⟩
  intro event member
  exact (List.mem_append.mp member).elim (saveSites event) (otherSites event)

end Rlp.X86_64
