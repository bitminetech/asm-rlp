import RlpProofs.X86_64.EncodeMeasuredSuccess

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference Rlp.Baseline

def encodeSuffixTrace (code output : Region) (sp items data scratch : Val) (iOff dOff scratchSpace : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  match rlp_measure records bytes scratchSpace with
  | .error _ => encodeMeasureFailTrace code.base sp
  | .ok _ =>
    let root := subtreeLength records bytes 0
    if wordLimit ≤ root+24 ∨ output.bytes < root+24 then
      encodeSizedFailTrace code.base sp scratch output.base output.bytes root
    else encodeUpperSuccessTrace code output sp items data scratch iOff dOff records bytes

def encodeLinkedTrace (code stack output : Region) (items data scratch : Val)
    (iOff dOff scratchSpace : Nat) (records : Array Record) (bytes : ByteArray) : List Event :=
  let sp := stack.base+64
  encodeSaveTrace code.base sp ++ encodeSetupTrace code.base sp ++
    (measureCallShape code.base items data scratch stack.base iOff dOff scratchSpace records bytes).map
      (stackEvent stack.base) ++
    encodeSuffixTrace code output (sp-56) items data scratch iOff dOff scratchSpace records bytes

private theorem encoder_at_stack (sp : Val) {events : List Event}
    (stack : ∀ e ∈ events, e.sp = sp) :
    events = (traceShape events).map (stackEvent sp) := by
  induction events with
  | nil => rfl
  | cons head tail ih =>
    have second := ih (fun e member => stack e (List.mem_cons_of_mem _ member))
    have eq := stack head List.mem_cons_self
    cases head
    simp [traceShape, Event.normalized, stackEvent] at eq ⊢
    exact ⟨eq, by simpa only [traceShape, List.map_map] using second⟩

structure EncodeWriteEffects (place : Placement) (before final : Cpu)
    (scratch output : Region) (records : Array Record) (bytes : ByteArray) : Prop where
  scratchWords : MeasuredSuffix final.mem scratch (lengths records bytes)
    (measureCallCutoff records bytes scratch.bytes)
  scratchFrame : ∀ a, scratch.Contains a →
    ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size a →
      final.mem.read a = before.mem.read a
  outputFrame : ∀ a, output.Contains a →
    (match rlp_encode records bytes scratch.bytes output.bytes with
      | .error _ => True
      | .ok wire => ¬ (Region.mk (output.base+8) (16+wire.size)).Contains a) →
    final.mem.read a = before.mem.read a

private theorem success_bounds {records : Array Record} {bytes : ByteArray} {scratch capacity : Nat}
    {sizes : Array Nat} {wire : ByteArray}
    (measure : rlp_measure records bytes scratch = .ok sizes)
    (success : rlp_encode records bytes scratch capacity = .ok wire) :
    24 + subtreeLength records bytes 0 < wordLimit ∧ 24 + subtreeLength records bytes 0 ≤ capacity := by
  obtain ⟨_, rfl⟩ := successful_measure_sizes measure
  have size := encode_size_of_measure_ok measure
  change rlp_encode_size records bytes scratch = (if wordLimit ≤ subtreeLength records bytes 0 + 24
    then .error .lengthOverflow else .ok (subtreeLength records bytes 0 + 24)) at size
  by_cases overflow : wordLimit ≤ subtreeLength records bytes 0 + 24
  · rw [if_pos overflow] at size
    simp only [rlp_encode, size, bind, Except.bind, Except.error.injEq] at success
    contradiction
  have fits : 24 + subtreeLength records bytes 0 < wordLimit := by omega
  rw [if_neg overflow] at size
  by_cases short : capacity < subtreeLength records bytes 0 + 24
  · have hs : capacity < 24 + subtreeLength records bytes 0 := by omega
    simp only [rlp_encode, size, bind, Except.bind] at success
    simp only [if_pos short] at success
    contradiction
  exact ⟨fits, by omega⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
/-- Every admitted x86 encoder call executes through the actual first
return. The serial run has the portable status and output layout even for
overflow and insufficient-capacity cases. -/
theorem encode_serial
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before) :
    let call := Call.encode items data scratch output iOff dOff records bytes
    ∃ final trace, runUntilReturn place.code.base (permits authority) sequential call.instructionBound 0 0 before =
      some (final, trace) ∧ returned place before final ∧ call.resultAt (memory final) (status final) ∧
      (∀ a, ¬place.stack.Contains a → ¬scratch.Contains a → ¬output.Contains a →
        final.mem.read a = before.mem.read a) ∧
      EncodeWriteEffects place before final scratch output records bytes ∧
      (∀ e ∈ trace, EncoderEventSite place.code.base e) ∧
      trace = encodeLinkedTrace place.code place.stack output items.base data.base scratch.base
        iOff dOff scratch.bytes records bytes ∧
      TraceInitialized (entryReadable (.measure items data scratch iOff dOff records bytes) (encodeMeasurePlace place))
        (fun _ => False)
        ((measureCallShape place.code.base items.base data.base scratch.base place.stack.base
          iOff dOff scratch.bytes records bytes).map (stackEvent place.stack.base)) := by
  let call := Call.encode items data scratch output iOff dOff records bytes
  let work := forwardWork records 0 records.size
  let fuel := work + 33
  let inner := (measureCallShape place.code.base items.base data.base scratch.base
    place.stack.base iOff dOff scratch.bytes records bytes).map (stackEvent place.stack.base)
  let suffix := encodeSuffixTrace place.code output (before.regs.get .rsp-56)
    items.base data.base scratch.base iOff dOff scratch.bytes records bytes
  let post := fun out : Cpu => fun events : List Event =>
    events = inner ++ suffix ∧
    TraceInitialized (entryReadable (.measure items data scratch iOff dOff records bytes) (encodeMeasurePlace place))
      (fun _ => False) inner ∧ returned place before out ∧ call.resultAt (memory out) (status out) ∧
      (∀ a, ¬place.stack.Contains a → ¬scratch.Contains a → ¬output.Contains a →
        out.mem.read a = before.mem.read a) ∧
    EncodeWriteEffects place before out scratch output records bytes
  have wf := entry.2.1.1.2.2.1
  obtain ⟨out, saves, setup, rest, saveShape, setupShape, run, fields, sites⟩ := encode_attach_measure
    (fuel := fuel) (post := post) entry (by
      intro measured trace fields initialized _ mainShape mainSP
      have traceEq : trace = inner := by rw [encoder_at_stack place.stack.base mainSP, mainShape]
      have innerInit : TraceInitialized
          (entryReadable (.measure items data scratch iOff dOff records bytes) (encodeMeasurePlace place))
          (fun _ => False) inner := traceEq ▸ initialized
      have ready := encode_measured_memory entry fields
      have sep := entry.2.2.1.2.2.2.2.2.1
      have stackSep : place.stack.Disjoint scratch :=
        (List.pairwise_cons.mp sep.1).1 scratch (by simp [call, Call.mutableRegions])
      have scratchSep : scratch.Disjoint output :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp sep.1).2).1 output (by simp [call, Call.mutableRegions])
      have measuredFrame (a : Val) (ins : scratch.Contains a) (away : ¬ writtenSlotRange scratch.base
          (measureCallCutoff records bytes scratch.bytes) records.size a) :
          measured.mem.read a = before.mem.read a :=
        (fields.scratchFrame a away).trans (encode_measure_ready_frame entry
          (fun overlap => stackSep a ⟨overlap, ins⟩))
      have idleEffects (final : Cpu) (same : final.mem = measured.mem) :
          EncodeWriteEffects place before final scratch output records bytes := by
        refine ⟨same.symm ▸ fields.scratchWords, ?_, ?_⟩
        · intro a inside away
          rw [same]
          exact measuredFrame a inside away
        · intro a inside _
          rw [same]
          exact ready.outputFrame a inside
      cases checked : rlp_measure records bytes scratch.bytes with
      | error err =>
        obtain ⟨out, tail, shape, run, abi, value, same⟩ := encode_refuse_measure (12+trace.length) entry fields checked
        have extended := runUntilReturn_moreFuel _ _ _ run (work+23)
        have budget : 10 + (work+23) = fuel := by dsimp [fuel]; omega
        rw [budget] at extended
        exact ⟨out, tail, extended, (by rw [traceEq, shape]; simp only [suffix, encodeSuffixTrace, checked]),
          innerInit, abi, value,
          (fun a outsideStack outsideScratch _ => (congrArg (fun m : Mem => m.read a) same).trans
            (ready.inputFrame a outsideStack outsideScratch)), idleEffects out same⟩
      | ok sizes =>
        cases encoded : rlp_encode records bytes scratch.bytes output.bytes with
        | error err =>
          obtain ⟨out, tail, shape, run, abi, value, same⟩ :=
            encode_refuse_after_successful_measure (12+trace.length) entry fields checked encoded
          have extended := runUntilReturn_moreFuel _ _ _ run (work+12)
          have budget : 21 + (work+12) = fuel := by dsimp [fuel]; omega
          rw [budget] at extended
          have refuse : wordLimit ≤ subtreeLength records bytes 0+24 ∨ output.bytes < subtreeLength records bytes 0+24 := by
            by_cases overflow : wordLimit ≤ subtreeLength records bytes 0+24
            · exact .inl overflow
            · by_cases short : output.bytes < subtreeLength records bytes 0+24
              · exact .inr short
              · obtain ⟨enough, _⟩ := successful_measure_sizes checked
                have success := (encode_stream wf scratch.bytes output.bytes enough (by omega) (by omega)).1
                rw [success] at encoded
                contradiction
          exact ⟨out, tail, extended,
            (by rw [traceEq, shape]; simp only [suffix, encodeSuffixTrace, checked, if_pos refuse]), innerInit, abi, value,
            (fun a outsideStack outsideScratch _ => (congrArg (fun m : Mem => m.read a) same).trans
              (ready.inputFrame a outsideStack outsideScratch)), idleEffects out same⟩
        | ok wire =>
          obtain ⟨fits, room⟩ := success_bounds checked encoded
          obtain ⟨out, tail, shape, run, abi, value, frame⟩ :=
            encode_measured_success (12+trace.length) entry fields checked fits room
          have encFrame (a : Val) (away : ¬ output.Contains a) :
              out.mem.read a = measured.mem.read a :=
            frame a (fun h => away (encodedWrite_inside ready.outputSized.1 room h))
          have sg (a : Val) (inside : scratch.Contains a) : out.mem.read a = measured.mem.read a :=
            encFrame a (fun h => scratchSep a ⟨inside, h⟩)
          obtain ⟨enough, _⟩ := successful_measure_sizes checked
          obtain ⟨ref, size⟩ := encode_stream wf scratch.bytes output.bytes enough fits room
          have eq := Except.ok.inj (ref.symm.trans encoded)
          rw [eq] at size
          have effects : EncodeWriteEffects place before out scratch output records bytes := by
            refine ⟨?_, fun a h n => (sg a h).trans (measuredFrame a h n), ?_⟩
            · intro i active
              have old := fields.scratchWords i active
              refine ⟨old.1, fun j => ?_⟩
              have space : status measured = 0 ∧ LengthsAt measured.mem.read scratch (lengths records bytes) := by
                obtain ⟨_, rfl⟩ := successful_measure_sizes checked
                simpa [Call.resultAt, checked] using fields.result
              have valid := space.2.1.1
              have room := space.2.2.1
              unfold scratchSize at room
              rw [lengths_size] at room
              have hi : i.val < records.size := by
                simpa only [lengths_size] using i.isLt
              exact (sg _ (code_address valid (by have := j.isLt; omega))).trans (old.2 j)
            · intro a inside away
              simp only [encoded] at away
              rw [size] at away
              exact (frame a away).trans (ready.outputFrame a inside)
          have succeeds : ¬(wordLimit ≤ subtreeLength records bytes 0+24 ∨
              output.bytes < subtreeLength records bytes 0+24) := by omega
          exact ⟨out, tail, run,
            (by rw [traceEq, shape]; simp only [suffix, encodeSuffixTrace, checked, if_neg succeeds]), innerInit, abi, value,
            (fun a outsideStack outsideScratch outsideOutput => (encFrame a outsideOutput).trans
              (ready.inputFrame a outsideStack outsideScratch)), effects⟩)
  have bound : measureFragmentBudget records + fuel + 6 + 6 ≤ call.instructionBound := by
    change measureFragmentBudget records + work + 33 + 6 + 6 ≤ 2048 *
      (1 + records.size + (records.foldl (fun n r => if r.kind = .bytes then n+r.length else n) 0))
    have iterations := total_child_iterations wf
    dsimp [work]
    rw [forwardWork_full]
    unfold measureFragmentBudget measureReverseBudget
    omega
  have exactFuel : measureFragmentBudget records+fuel+6+6 +
      (call.instructionBound - (measureFragmentBudget records+fuel+6+6)) = call.instructionBound := by omega
  refine ⟨out, saves++(setup++rest), exactFuel ▸ runUntilReturn_moreFuel _ _ _ run _,
    fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2.1, fields.2.2.2.2.2, sites, ?_, fields.2.1⟩
  rw [encodeLinkedTrace, saveShape, setupShape, fields.1, encode_stack_pointer entry, List.append_assoc,
    List.append_assoc]
  simp only [inner, suffix, encode_stack_pointer entry]

end Rlp.X86_64
