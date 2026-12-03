import RlpProofs.X86_64.EncodeMeasuredMemory
import RlpProofs.X86_64.EncodeSizeAfterMeasure
import RlpProofs.X86_64.EncodeMeasureStatus
import RlpProofs.X86_64.EncodeCapacity
import RlpProofs.X86_64.EncodeFinalStatus

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem encode_linked_pc {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode call place authority before) {off : Nat} (inside : off < image.size) :
    canonical (place.code.base + BitVec.ofNat 64 off) = true := by
  apply entry.2.2.2.2.canonicalFootprint
  exact ⟨place.code, by simp, code_address entry.2.2.1.1 (Nat.lt_of_lt_of_le inside entry.2.2.2.2.codeSize)⟩

def encodeExitTrace (base sp : Val) (exit : EncoderExit) : List Event :=
  (encodeFinalShape base exit).map (stackEvent sp) ++ encodeRestoreTrace base sp

theorem encode_error_status_return
    {call : Call} {place : Placement} {authority : Authority} {before state : Cpu} (exit : EncoderExit) (tick : Nat)
    (entry : Entry target .encode call place authority before)
    (pc : state.rip = place.code.base + BitVec.ofNat 64 exit.offset)
    (loaded : ImageLoaded place.code.base state.mem) (live : state.ms = none)
    (stack : state.regs.get .rsp = before.regs.get .rsp - 56)
    (frame : ∀ a, place.stack.Contains a →
      state.mem.read a = (encodeMeasureReady place.code.base before).mem.read a) :
    ∃ out trace, trace = encodeExitTrace place.code.base (before.regs.get .rsp-56) exit ∧
      runUntilReturn place.code.base (permits authority) sequential 10 0 tick state = some (out, trace) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
      out.mem = state.mem ∧ out.ms = none ∧ out.flags.df = state.flags.df ∧
      (∀ r ∈ calleeSaved, out.regs.get r = before.regs.get r) ∧ out.regs.get .rax = exit.value := by
  let post := fun out : Cpu => fun tail : List Event =>
    tail = encodeRestoreTrace place.code.base (before.regs.get .rsp-56) ∧
    out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
    out.mem = state.mem ∧ out.ms = none ∧ out.flags.df = state.flags.df ∧
    (∀ r ∈ calleeSaved, out.regs.get r = before.regs.get r) ∧ out.regs.get .rax = exit.value
  have fetch : ∀ row ∈ [(0x553, 2), (0x555, 2), (0x557, 5), (0x55c, 2), (0x55e, 5)],
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply encode_grants_fetch entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨out, head, tail, _, headShape, run, fields⟩ :=
    encode_final_status exit (fuel := 8) (tick := tick) (post := post) pc live loaded
      (encode_linked_pc entry (off := 0x563) (by decide +kernel)) fetch (by
        intro next steps _ nextPC nextLive mem status kept direction
        have nextStack := (kept .rsp (by decide)).trans stack
        obtain ⟨out, tail, tailShape, run, rip, sp, finalMem, finalLive, df, abi, rax⟩ :=
          encode_return_from_frame entry (tick + steps) nextPC (mem.symm ▸ loaded) nextLive nextStack (by rwa [mem])
        rw [nextStack] at tailShape
        exact ⟨out, tail, run, tailShape, rip, sp, finalMem.trans mem, finalLive, df.trans direction, abi, rax.trans status⟩)
  exact ⟨out, head ++ tail, by rw [encodeExitTrace, headShape, stack, fields.1], run, fields.2⟩

private theorem failed_encode_has_measure_error
    {records : Array Record} {bytes : ByteArray} {capacity scratch : Nat} {err : Status}
    (failure : rlp_measure records bytes scratch = .error err) :
    rlp_encode records bytes scratch capacity = .error err ∧ err.code ≠ 0 := by
  have er := encode_size_of_measure_error failure
  exact ⟨by simp [rlp_encode, er.1, bind, Except.bind], er.2⟩

def encodeMeasureFailTrace (base sp : Val) : List Event :=
  (encodeStatusShape base).map (stackEvent sp) ++ encodeRestoreTrace base sp

def encodeSizedFailTrace (base sp scratch output : Val) (capacity root : Nat) : List Event :=
  ((encodeStatusShape base ++ encodeCarryShape base scratch).map (stackEvent sp)) ++
    if wordLimit ≤ root+24 then encodeExitTrace base sp .overflow
    else (encodeCapacityShape base output capacity).map (stackEvent sp) ++ encodeExitTrace base sp .capacity

set_option maxRecDepth 12000 in
/-- Read-only native encoder refusal when its actual internal measure
returned an error. The outer caller receives that same status. -/
theorem encode_refuse_measure
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before measured : Cpu} {err : Status}
    (tick : Nat)
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before)
    (fields : EncodeMeasured place before measured items data scratch output iOff dOff records bytes)
    (failure : rlp_measure records bytes scratch.bytes = .error err) :
    ∃ out trace, trace = encodeMeasureFailTrace place.code.base (before.regs.get .rsp-56) ∧ runUntilReturn place.code.base (permits authority) sequential 10 0 tick measured = some (out, trace) ∧
      returned place before out ∧
      (Call.encode items data scratch output iOff dOff records bytes).resultAt (memory out) (status out) ∧
      out.mem = measured.mem := by
  have value : status measured = err.code := by simpa [Call.resultAt, failure] using fields.result
  obtain ⟨reference, nonzero⟩ := failed_encode_has_measure_error (capacity := output.bytes) failure
  have failed : measured.regs.get .rax ≠ 0 := by
    intro zero
    exact nonzero (value.symm.trans (congrArg BitVec.toNat zero))
  have facts := encode_measured_memory entry fields
  let post := fun out : Cpu => fun suffix : List Event =>
    suffix = encodeRestoreTrace place.code.base (before.regs.get .rsp-56) ∧ returned place before out ∧
    (Call.encode items data scratch output iOff dOff records bytes).resultAt (memory out) (status out) ∧
    out.mem = measured.mem
  obtain ⟨out, leading, suffix, _, statusShape, run, result⟩ :=
    encode_measure_status (post := post) (fuel := 8) (tick := tick)
      fields.pc fields.live facts.code (encode_linked_pc entry (off := 0x563) (by decide +kernel))
      (encode_grants_fetch entry (off := 0x3bf) (by decide +kernel))
      (encode_grants_fetch entry (off := 0x3c2) (by decide +kernel)) (by
        intro next pc live mem regs df
        rw [if_neg failed] at pc
        obtain ⟨out, trace, shape, run, rip, sp, memOut, outLive, outDF, abi, rax⟩ :=
          encode_return_from_frame entry (tick + 2) pc (mem.symm ▸ facts.code) live
            (by rw [regs]; exact fields.stack) (by rw [mem]; exact facts.stack)
        have carried : status out = err.code := by
          change (out.regs.get .rax).toNat = _
          rw [rax, regs]
          exact value
        rw [regs, fields.stack] at shape
        exact ⟨out, trace, run, shape,
          ⟨rip, sp, abi, outDF.trans (df.trans (fields.direction.trans entry.2.2.2.2.df)), outLive⟩,
          by simpa [Call.resultAt, reference] using carried, memOut.trans mem⟩)
  exact ⟨out, leading ++ suffix, by rw [encodeMeasureFailTrace, statusShape, fields.stack, result.1], run, result.2⟩

theorem successful_measure_sizes {records : Array Record} {bytes : ByteArray} {scratch : Nat}
    {sizes : Array Nat} (ok : rlp_measure records bytes scratch = .ok sizes) :
    scratchSize records.size ≤ scratch ∧ sizes = lengths records bytes := by
  by_cases short : scratch < scratchSize records.size
  · rw [measure_short records bytes scratch short] at ok
    contradiction
  · have enough := Nat.le_of_not_gt short
    rw [measure_sufficient records bytes scratch enough] at ok
    split at ok
    · contradiction
    · exact ⟨enough, (Except.ok.inj ok).symm⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- Once measure succeeds, the actual encoder returns any reference sizing
error without writing its output region. The two native failure branches
are independent overflow and output-capacity refusal. -/
theorem encode_refuse_after_successful_measure
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before measured : Cpu} {err : Status}
    (tick : Nat)
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before)
    (fields : EncodeMeasured place before measured items data scratch output iOff dOff records bytes)
    {sizes : Array Nat} (measuredOK : rlp_measure records bytes scratch.bytes = .ok sizes)
    (failure : rlp_encode records bytes scratch.bytes output.bytes = .error err) :
    ∃ out trace, trace = encodeSizedFailTrace place.code.base (before.regs.get .rsp-56)
      scratch.base output.base output.bytes (subtreeLength records bytes 0) ∧ runUntilReturn place.code.base (permits authority) sequential 21 0 tick measured = some (out, trace) ∧
      returned place before out ∧
      (Call.encode items data scratch output iOff dOff records bytes).resultAt (memory out) (status out) ∧
      out.mem = measured.mem := by
  let base := place.code.base
  let call := Call.encode items data scratch output iOff dOff records bytes
  let root := subtreeLength records bytes 0
  have wf := entry.2.1.1.2.2.1
  obtain ⟨enough, rfl⟩ := successful_measure_sizes measuredOK
  have result : status measured = 0 ∧ LengthsAt measured.mem.read scratch (lengths records bytes) := by
    simpa [Call.resultAt, measuredOK] using fields.result
  have readyFacts := encode_measured_memory entry fields
  have zero : measured.regs.get .rax = 0 := BitVec.eq_of_toNat_eq result.1
  have atZero : 0 < (lengths records bytes).size := by simpa only [lengths_size] using wf.nonempty
  have rootWord : WordAt measured.mem.read scratch.base 8 root := by
    have width : (lengths records bytes)[0] = root := by
      unfold root subtreeLength
      rw [Array.getElem?_eq_getElem atZero]
      rfl
    simpa only [Nat.mul_zero, Nat.add_zero, width] using result.2.2.2 ⟨0, atZero⟩
  have portable : rlp_encode_size records bytes scratch.bytes =
      if wordLimit ≤ root + 24 then .error .lengthOverflow else .ok (root + 24) :=
    encode_size_of_measure_ok measuredOK
  have rootFits : root < wordLimit := rootWord.1
  have headHeader : output.Valid ∧ 8 ≤ output.bytes := ⟨readyFacts.outputSized.1, readyFacts.outputSized.2.2.1⟩
  have write := entry.2.2.1.2.2.2.2.2.2.2.2
  have fetch (off len : Nat) (inside : off + len ≤ image.size) :
      permits authority ⟨.fetch, base + BitVec.ofNat 64 off, len⟩ = true := encode_grants_fetch entry inside
  let sp := before.regs.get .rsp - 56
  let final := if wordLimit ≤ root+24 then encodeExitTrace base sp .overflow
    else (encodeCapacityShape base output.base output.bytes).map (stackEvent sp) ++ encodeExitTrace base sp .capacity
  let post := fun out : Cpu => fun _ : List Event => returned place before out ∧
    call.resultAt (memory out) (status out) ∧ out.mem = measured.mem
  have upperExit (selected : EncoderExit) (state : Cpu) (t : Nat)
      (pc : state.rip = base + BitVec.ofNat 64 selected.offset)
      (live : state.ms = none) (mem : state.mem = measured.mem)
      (stack : state.regs.get .rsp = before.regs.get .rsp - 56)
      (df : state.flags.df = before.flags.df)
      (statusMatch : selected.value.toNat = err.code) :
      ∃ out trace, trace = encodeExitTrace base sp selected ∧
        runUntilReturn base (permits authority) sequential 10 0 t state = some (out, trace) ∧
        post out trace := by
    obtain ⟨out, trace, traceEq, run, rip, sp, memory, living, direction, abi, rax⟩ :=
      encode_error_status_return selected t entry pc (mem.symm ▸ readyFacts.code) live stack (by
        rw [mem]
        exact readyFacts.stack)
    refine ⟨out, trace, traceEq, run,
      ⟨rip, sp, abi, direction.trans (df.trans entry.2.2.2.2.df), living⟩, ?_, memory.trans mem⟩
    have actual : status out = err.code := (congrArg BitVec.toNat rax).trans statusMatch
    simpa [call, Call.resultAt, failure] using actual
  let afterStatus := fun out events =>
    events = (encodeCarryShape base scratch.base).map (stackEvent sp) ++ final ∧ post out events
  let afterCarry := fun out events => events = final ∧ post out events
  let afterCapacity := fun out events => events = encodeExitTrace base sp .capacity ∧ post out events
  obtain ⟨out, leading, suffix, _, statusShape, run, answer⟩ :=
    encode_measure_status (post := afterStatus) (fuel := 19) (tick := tick)
      fields.pc fields.live readyFacts.code (encode_linked_pc entry (off := 0x563) (by decide +kernel))
      (fetch 0x3bf 3 (by decide +kernel)) (fetch 0x3c2 6 (by decide +kernel)) (by
        intro checked start live mem regs direction
        rw [if_pos zero] at start
        have fetchCarry : ∀ row ∈ [(0x3c8, 4), (0x3cc, 3), (0x3cf, 4), (0x3d3, 6)],
            permits authority ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
          intro row member
          apply fetch
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl <;> decide +kernel
        have readRoot : permits authority ⟨.read, checked.regs.get .rbp + 8, 8⟩ = true := by
          rw [regs, fields.scratchArg]
          apply permits_of_lanes
          intro lane inside
          change authority.readable (scratch.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 lane)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have space := result.2.2.1
          have count := wf.nonempty
          unfold scratchSize at space
          rw [lengths_size] at space
          exact (write _ (.inr ⟨scratch, by simp [Call.mutableRegions],
            code_address result.2.1.1 (by omega)⟩)).1
        obtain ⟨out, carried, suffix, _, carryShape, combined, fieldsAfter⟩ :=
          encode_root_size_carry (post := afterCarry) (fuel := 15) (tick := tick + 2)
            start live (mem.symm ▸ readyFacts.code)
            (by rw [mem, regs, fields.scratchArg]; exact rootWord)
            (encode_linked_pc entry (off := 0x55e) (by decide +kernel)) fetchCarry readRoot (by
              intro sized reach live memory r9 kept df
              have currentMem := memory.trans mem
              have currentStack := (kept .rsp (by decide) (by decide)).trans
                ((congrArg (Regs.get · .rsp) regs).trans fields.stack)
              have currentDF := df.trans (direction.trans fields.direction)
              by_cases overflow : wordLimit ≤ root + 24
              · rw [if_pos overflow] at reach
                have errEq : err = .lengthOverflow := by
                  rw [if_pos overflow] at portable
                  have ref : rlp_encode records bytes scratch.bytes output.bytes = .error .lengthOverflow := by
                    simp [rlp_encode, portable, bind, Except.bind]
                  exact Except.error.inj (failure.symm.trans ref)
                obtain ⟨out, trace, shape, run, ending⟩ :=
                  upperExit .overflow sized (tick + 2 + 4) reach live currentMem currentStack currentDF (by rw [errEq]; rfl)
                exact ⟨out, trace, runUntilReturn_moreFuel _ _ _ run 5, by simpa only [final, if_pos overflow] using shape, ending⟩
              · rw [if_neg overflow] at reach
                have short : output.bytes < root + 24 := by
                  by_cases fits : output.bytes < root + 24
                  · exact fits
                  · have room : 24 + subtreeLength records bytes 0 ≤ output.bytes := by
                      change _ + root ≤ _
                      omega
                    have noOverflow : 24 + subtreeLength records bytes 0 < wordLimit := by
                      change _ + root < _
                      omega
                    rw [(encode_stream wf scratch.bytes output.bytes enough noOverflow room).1] at failure
                    contradiction
                have errEq : err = .bufferTooSmall := by
                  rw [if_neg overflow] at portable
                  have ref : rlp_encode records bytes scratch.bytes output.bytes = .error .bufferTooSmall := by
                    simp [rlp_encode, portable, short, bind, Except.bind]
                  exact Except.error.inj (failure.symm.trans ref)
                have outPtr : sized.regs.get .r13 = output.base :=
                  (kept .r13 (by decide) (by decide)).trans
                    ((congrArg (Regs.get · .r13) regs).trans fields.outputArg)
                have fetchCap : ∀ row ∈ [(0x3d9, 4), (0x3dd, 4), (0x3e1, 6), (0x3e7, 3), (0x3ea, 6)],
                    permits authority ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
                  intro row member
                  apply fetch
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
                have readCap : permits authority ⟨.read, sized.regs.get .r13, 8⟩ = true := by
                  rw [outPtr]
                  apply permits_of_lanes
                  intro lane inside
                  exact (write _ (.inr ⟨output, by simp [Call.mutableRegions],
                    code_address headHeader.1 (by have := headHeader.2; omega)⟩)).1
                obtain ⟨out, cap, rest, _, capacityShape, actual, data⟩ :=
                  encode_capacity_guard (post := afterCapacity) (fuel := 10) (tick := tick + 2 + 4) reach live
                    (currentMem.symm ▸ readyFacts.code) (by rw [currentMem, outPtr]; exact readyFacts.outputSized.2.2.2)
                    r9 rootFits (encode_linked_pc entry (off := 0x557) (by decide +kernel)) fetchCap readCap (by
                      intro refused steps _ branch running saved keep direction
                      rw [if_pos short] at branch
                      obtain ⟨out, suffix, shape, run, result⟩ := upperExit .capacity refused (tick + 2 + 4 + steps) branch running
                        (saved.trans currentMem) ((keep .rsp (by decide)).trans currentStack)
                        (direction.trans currentDF) (by rw [errEq]; rfl)
                      exact ⟨out, suffix, run, shape, result⟩)
                rw [outPtr, currentStack] at capacityShape
                exact ⟨out, cap ++ rest, actual, by dsimp [final]; rw [if_neg overflow, capacityShape, data.1], data.2⟩)
        rw [regs, fields.scratchArg, fields.stack] at carryShape
        exact ⟨out, carried ++ suffix, combined, by rw [carryShape, fieldsAfter.1], fieldsAfter.2⟩)
  exact ⟨out, leading ++ suffix, by rw [encodeSizedFailTrace, statusShape, fields.stack, answer.1,
    List.map_append, List.append_assoc], run, answer.2⟩

end Rlp.X86_64
