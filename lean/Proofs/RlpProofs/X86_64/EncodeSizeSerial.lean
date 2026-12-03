import RlpProofs.X86_64.EncodeSizeSliceFacts
import RlpProofs.WorkBound

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

structure EncodeSizeExit
    (call : Call) (place : Placement) (before out : Cpu) (scratch output : Region)
    (records : Array Record) (bytes : ByteArray) : Prop where
  result : call.resultAt (memory out) (status out)
  rip : out.rip = place.returnAddress
  rsp : out.regs.get .rsp = before.regs.get .rsp + 8
  live : out.ms = none
  df : out.flags.df = before.flags.df
  abi : ∀ r ∈ calleeSaved, out.regs.get r = before.regs.get r
  frame : ∀ a, ¬ place.stack.Contains a → ¬ scratch.Contains a → ¬ output.Contains a →
    out.mem.read a = before.mem.read a
  scratchWords : MeasuredSuffix out.mem scratch (lengths records bytes)
    (measureCallCutoff records bytes scratch.bytes)
  scratchFrame : ∀ a, scratch.Contains a →
    ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size a →
    out.mem.read a = before.mem.read a
  outputError : status out ≠ 0 → ∀ a, output.Contains a → out.mem.read a = before.mem.read a

def encodeSizeContinuationTrace (base sp scratch output : Val)
    (records : Array Record) (bytes : ByteArray) (capacity : Nat) : List Event :=
  match rlp_measure records bytes capacity with
  | .error _ => encodeSizeStatusTrace base sp ++ encodeSizeReturnTrace base sp
  | .ok sizes => encodeSizeSuccessTrace base sp scratch output (sizes[0]?.getD 0)

def encodeSizeTrace (base sp items data scratch output : Val)
    (itemOffset dataOffset capacity : Nat) (records : Array Record) (bytes : ByteArray) : List Event :=
  encodeSizePrologueTrace base sp ++
    ((measureCallShape base items data scratch (sp - 32) itemOffset dataOffset capacity records bytes).map
      (stackEvent (sp - 32)) ++
      encodeSizeContinuationTrace base (sp - 24) scratch output records bytes capacity)

private theorem successful_length_count {records : Array Record} {data : ByteArray} {scratch : Nat}
    {sizes : Array Nat} (success : rlp_measure records data scratch = .ok sizes) :
    sizes.size = records.size := by
  by_cases short : scratch < scratchSize records.size
  · rw [measure_short records data scratch short] at success
    contradiction
  · rw [measure_sufficient records data scratch (Nat.le_of_not_gt short)] at success
    split at success
    · contradiction
    · cases success
      exact lengths_size records data

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
/-- Actual linked x86-64 execution returns the portable sizing result and
preserves the outer ABI for every well-formed sizing call. -/
theorem encode_size_serial
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before) :
    let call := Call.encodeSize items data scratch output itemOffset dataOffset records bytes
    ∃ out trace, runUntilReturn place.code.base (permits authority) sequential
      call.instructionBound 0 0 before = some (out, trace) ∧
      EncodeSizeExit call place before out scratch output records bytes ∧
      trace = encodeSizeTrace place.code.base (before.regs.get .rsp) items.base data.base scratch.base
        output.base itemOffset dataOffset scratch.bytes records bytes ∧ EncodeSizeTraceFacts call place trace := by
  let call := Call.encodeSize items data scratch output itemOffset dataOffset records bytes
  let sp := before.regs.get .rsp
  let base := place.code.base
  let inner := (measureCallShape base items.base data.base scratch.base (sp - 32)
    itemOffset dataOffset scratch.bytes records bytes).map (stackEvent (sp - 32))
  let suffix := encodeSizeContinuationTrace base (sp - 24) scratch.base output.base records bytes scratch.bytes
  let post := fun out : Cpu => fun trace : List Event =>
    EncodeSizeExit call place before out scratch output records bytes ∧ trace = inner ++ suffix ∧
      EncodeSizeTraceFacts call place (encodeSizePrologueTrace base sp ++ trace)
  obtain ⟨⟨_, _, wf, _⟩, outputValid, _, outputBytes⟩ := entry.2.1
  obtain ⟨_, _, _, _, _, separated, _, _, write⟩ := entry.2.2.1
  have cursor : before.regs.get .rsp - 24 = place.stack.base + 8 := by
    rw [encode_size_stack_pointer entry, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (place.stack.base + ·) (show (32 : Val) + -24 = 8 by decide +kernel)
  have args : before.regs.get .rdi = items.base ∧ before.regs.get .rsi = data.base ∧
      before.regs.get .rdx = scratch.base ∧ before.regs.get .rcx = output.base := by
    simpa [Call.argumentPointers] using entry.2.2.2.2.arguments
  obtain ⟨out, start, tail, _, whole, fields, headEq⟩ :=
    encode_size_attach (post := post) (fuel := 11) entry (by
      intro measured trace result pc stack live df rbxs rbps abi frame suffixWords scratchFrame initialized siteFacts shape
      have rbx : measured.regs.get .rbx = scratch.base := rbxs.trans args.2.2.1
      have rbp : measured.regs.get .rbp = output.base := rbps.trans args.2.2.2
      obtain ⟨loaded, saved⟩ := encode_size_measure_frame entry frame
      have scratchOut : scratch.Disjoint output :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp separated.1).2).1 output (by simp)
      have outputFrame (addr : Val) (inOut : output.Contains addr) :
          measured.mem.read addr = before.mem.read addr := by
        have noStack := fun inside =>
          (List.pairwise_cons.mp separated.1).1 output (by simp [Call.mutableRegions]) addr ⟨inside, inOut⟩
        have noScratch := fun inside => scratchOut addr ⟨inside, inOut⟩
        exact (frame addr noScratch).trans (encode_size_frame_preserves entry noStack)
      have oldFrame (a : Val) (notStack : ¬ place.stack.Contains a) (notScratch : ¬ scratch.Contains a) :
          measured.mem.read a = before.mem.read a :=
        (frame a notScratch).trans (encode_size_frame_preserves entry notStack)
      cases hm : rlp_measure records bytes scratch.bytes with
      | error err =>
        have measureStatus : status measured = err.code := by
          simpa [Call.resultAt, hm] using result
        obtain ⟨sizeError, nonzero⟩ := encode_size_of_measure_error hm
        have fails : measured.regs.get .rax ≠ 0 := by
          intro zero
          have observed := congrArg BitVec.toNat zero
          exact nonzero (measureStatus.symm.trans observed)
        obtain ⟨out, suffixTrace, run, rip, sp, p, b, mem, living, direction, same, observed⟩ :=
          encode_size_after_failure (6 + trace.length) entry pc live loaded fails stack saved
        have resultStatus : status out = err.code :=
          (congrArg BitVec.toNat (same .rax (by decide) (by decide) (by decide))).trans measureStatus
        refine ⟨out, suffixTrace, runUntilReturn_moreFuel _ _ _ run 5, ?_, ?_, ?_⟩
        · refine ⟨?_, rip, sp, living, direction.trans df, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [call, Call.resultAt, sizeError] using resultStatus
          · intro r member
            by_cases isP : r = .rbp
            · simpa [isP] using p
            by_cases isB : r = .rbx
            · simpa [isB] using b
            have notSP : r ≠ .rsp := by
              intro eq
              subst r
              simp [calleeSaved] at member
            exact (same r notSP isP isB).trans (abi r member isB isP)
          · intro a outsideStack outsideScratch _
            rw [mem]
            exact oldFrame a outsideStack outsideScratch
          · exact mem.symm ▸ suffixWords
          · intro a inside unwritten
            rw [mem]
            exact scratchFrame a inside unwritten
          · intro _ a inside
            rw [mem]
            exact outputFrame a inside
        · rw [shape, observed]
          unfold suffix encodeSizeContinuationTrace
          rw [hm]
        · rw [observed]
          apply encode_size_slice_facts entry shape initialized siteFacts
          · intro a member
            exact (encode_size_failure_reads_ready entry a member).imp_right Or.inl
          · exact fun _ => encode_size_failure_sites _ _
          · rw [cursor]
            exact wrapper_failure_stack _ entry.2.2.2.1 entry.2.2.1.2.1
      | ok sizes =>
        have successFields : status measured = 0 ∧ LengthsAt (memory measured) scratch sizes := by
          simpa [Call.resultAt, hm] using result
        have count := successful_length_count hm
        have someSizes : 0 < sizes.size := by have := wf.nonempty; omega
        have value : sizes[0]?.getD 0 = sizes[0] := by
          rw [Array.getElem?_eq_getElem someSizes]
          rfl
        let root := sizes[0]?.getD 0
        have rootWord : WordAt measured.mem.read (measured.regs.get .rbx) 8 root := by
          rw [rbx, show root = sizes[0] from value]
          exact successFields.2.2.2 ⟨0, someSizes⟩
        have zero : measured.regs.get .rax = 0 :=
          BitVec.eq_of_toNat_eq successFields.1
        have rootLane (lane : Nat) (inside : lane < 8) :
            scratch.Contains (scratch.base + 8 + BitVec.ofNat 64 lane) := by
          change scratch.Contains (scratch.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 lane)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have enough := successFields.2.2.1
          apply code_address successFields.2.1.1
          unfold scratchSize at enough
          omega
        have reads : permits authority ⟨.read, measured.regs.get .rbx + 8, 8⟩ = true := by
          rw [rbx]
          apply permits_of_lanes
          intro lane inside
          exact (write _ (.inr ⟨scratch, by simp [Call.mutableRegions], rootLane lane inside⟩)).1
        have outputLane (lane : Nat) (inside : lane < 8) :
            output.Contains (measured.regs.get .rbp + BitVec.ofNat 64 lane) := by
          rw [rbp]
          exact code_address outputValid (by omega)
        have writes : permits authority ⟨.write, measured.regs.get .rbp, 8⟩ = true := by
          apply permits_of_lanes
          intro lane inside
          exact (write _ (.inr ⟨output, by simp [Call.mutableRegions], outputLane lane inside⟩)).2
        have outsideCode (i : Nat) (bound : i < 8) := fun (h : place.code.Contains _) =>
          separated.2 output (by simp [Call.mutableRegions]) place.code (by simp) _
            ⟨outputLane i bound, h⟩
        have outsideStack (i : Nat) (bound : i < 8) := fun (h : place.stack.Contains _) =>
          (List.pairwise_cons.mp separated.1).1 output (by simp [Call.mutableRegions]) _
            ⟨h, outputLane i bound⟩
        obtain ⟨out, suffixTrace, run, finished, observed⟩ :=
          encode_size_after_success (6 + trace.length) entry pc live loaded zero rootWord stack saved reads
            writes outsideCode outsideStack
        obtain ⟨rip, sp, p, b, living, direction, same, finish⟩ := finished
        have ref := encode_size_of_measure_ok hm
        change rlp_encode_size records bytes scratch.bytes =
          (if wordLimit ≤ root + 24 then .error .lengthOverflow else .ok (root + 24)) at ref
        refine ⟨out, suffixTrace, run, ?_, ?_, ?_⟩
        · have resultScratch (a : Val) (inside : scratch.Contains a) :
              out.mem.read a = measured.mem.read a := by
            by_cases overflow : wordLimit ≤ root + 24
            · rw [if_pos overflow] at finish
              rw [finish.2]
            · rw [if_neg overflow] at finish
              rw [finish.2]
              apply writeN_frame
              intro i hi eq
              exact scratchOut a ⟨inside, eq ▸ outputLane i hi⟩
          refine ⟨?_, rip, sp, living, direction.trans df, ?_, ?_, ?_, ?_, ?_⟩
          · by_cases overflow : wordLimit ≤ root + 24
            · rw [if_pos overflow] at finish ref
              have overflowStatus : status out = Status.lengthOverflow.code := congrArg BitVec.toNat finish.1
              simpa [call, Call.resultAt, ref] using overflowStatus
            · rw [if_neg overflow] at finish ref
              have successStatus : status out = 0 := congrArg BitVec.toNat finish.1
              have word : WordAt (memory out) output.base 0 (root + 24) := by
                change WordAt out.mem.read output.base 0 (root + 24)
                rw [finish.2, rbp]
                have written := write_word_at measured.mem output.base 0 (root + 24) (Nat.lt_of_not_ge overflow)
                change WordAt (measured.mem.writeSize .q (output.base + 0#64) _).read _ _ _ at written
                rwa [BitVec.add_zero] at written
              simpa [call, Call.resultAt, ref] using And.intro successStatus word
          · intro r member
            by_cases isP : r = .rbp
            · simpa [isP] using p
            by_cases isB : r = .rbx
            · simpa [isB] using b
            exact (same r member isP isB).trans (abi r member isB isP)
          · intro a notStack notScratch notOutput
            by_cases overflow : wordLimit ≤ root + 24
            · rw [if_pos overflow] at finish
              rw [finish.2]
              exact oldFrame a notStack notScratch
            · rw [if_neg overflow] at finish
              rw [finish.2]
              refine Eq.trans ?_ (oldFrame a notStack notScratch)
              apply writeN_frame
              intro lane bound eq
              exact notOutput (eq ▸ outputLane lane bound)
          · intro i written
            have word := suffixWords i written
            refine ⟨word.1, fun lane => ?_⟩
            have spans : 8 + 8 * i.val + lane.val < scratch.bytes := by
              have enough := successFields.2.2.1
              have eq := lengths_size records bytes
              have bound := i.isLt
              have laneBound := lane.isLt
              unfold scratchSize at enough
              omega
            rw [resultScratch _ (code_address successFields.2.1.1 spans)]
            exact word.2 lane
          · intro a inside unwritten
            exact (resultScratch a inside).trans (scratchFrame a inside unwritten)
          · intro nonzero a inside
            by_cases overflow : wordLimit ≤ root + 24
            · rw [if_pos overflow] at finish
              rw [finish.2]
              exact outputFrame a inside
            · rw [if_neg overflow] at finish
              exact False.elim (nonzero (congrArg BitVec.toNat finish.1))
        · rw [shape, observed, rbx, rbp]
          unfold suffix encodeSizeContinuationTrace
          rw [hm]
        · rw [observed, rbx, rbp]
          apply encode_size_slice_facts entry shape initialized siteFacts
          · intro a member
            apply encode_size_success_reads_ready entry _ a member
            rw [shape]
            exact encode_size_measured_root_written _ _ _ _ _ _ _ _ wf hm
          · exact fun _ => encode_size_success_sites _ _ _ _ _
          · rw [cursor]
            apply wrapper_success_stack _ _ _ _ entry.2.2.2.1 entry.2.2.1.2.1
            · intro a member inside
              obtain ⟨i, index, rfl⟩ := List.mem_map.mp member
              exact (List.pairwise_cons.mp separated.1).1 scratch (by simp [Call.mutableRegions]) _
                ⟨inside, rootLane i (List.mem_range.mp index)⟩
            · intro a member inside
              obtain ⟨i, index, rfl⟩ := List.mem_map.mp member
              exact outsideStack i (List.mem_range.mp index) (rbp.symm ▸ inside))
  have fuelBound : measureFragmentBudget records + 11 + 6 ≤ call.instructionBound := by
    have iterations := total_child_iterations wf
    change measureFragmentBudget records + 11 + 6 ≤ 2048 * (1 + records.size)
    unfold measureFragmentBudget measureReverseBudget
    omega
  have fuel : (measureFragmentBudget records + 11 + 6) +
      (call.instructionBound - (measureFragmentBudget records + 11 + 6)) = call.instructionBound := by omega
  have complete := runUntilReturn_moreFuel _ _ _ whole
    (call.instructionBound - (measureFragmentBudget records + 11 + 6))
  rw [fuel] at complete
  refine ⟨out, start ++ tail, complete, fields.1, ?_, ?_⟩
  · rw [headEq, fields.2.1]
    rfl
  · rw [headEq]
    exact fields.2.2

end Rlp.X86_64
