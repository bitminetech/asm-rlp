import RlpProofs.X86_64.EncodeForwardTraceRanges
import RlpProofs.X86_64.EncodeStackHistory

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Reference Rlp.Layout

def encodeBodyShape (code output : Region) (items data scratch : Val) (iOff dOff scratchSpace : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  encodeStatusShape code.base ++
    match rlp_measure records bytes scratchSpace with
    | .error _ => []
    | .ok _ =>
      let root := subtreeLength records bytes 0
      encodeCarryShape code.base scratch ++
        if wordLimit ≤ root+24 then encodeFinalShape code.base .overflow
        else encodeCapacityShape code.base output.base output.bytes ++
          if output.bytes < root+24 then encodeFinalShape code.base .capacity
          else encodeHeaderShape code.base output.base ++ encodeInitShape code.base items data ++
            forwardShape code output (items+BitVec.ofNat 64 iOff) (data+BitVec.ofNat 64 dOff)
              (scratch+8) records bytes 0 records.size ++ encodeFinalShape code.base .success

theorem encode_suffix_shape (code output : Region) (sp items data scratch : Val)
    (iOff dOff scratchSpace : Nat) (records : Array Record) (bytes : ByteArray) :
    encodeSuffixTrace code output sp items data scratch iOff dOff scratchSpace records bytes =
      (encodeBodyShape code output items data scratch iOff dOff scratchSpace records bytes).map (stackEvent sp) ++
        encodeRestoreTrace code.base sp := by
  unfold encodeBodyShape encodeSuffixTrace
  cases answer : rlp_measure records bytes scratchSpace with
  | error e => simp [encodeMeasureFailTrace]
  | ok sizes =>
    dsimp only
    by_cases over : wordLimit ≤ subtreeLength records bytes 0+24
    · simp only [if_pos over, if_pos (.inl over : wordLimit ≤ _ ∨ _),
        encodeSizedFailTrace, encodeExitTrace, List.map_append, List.append_assoc]
    · by_cases short : output.bytes < subtreeLength records bytes 0+24
      · simp only [if_neg over, if_pos short, if_pos (.inr short : _ ∨ output.bytes < _),
          encodeSizedFailTrace, encodeExitTrace, List.map_append, List.append_assoc]
      · have yes : ¬(wordLimit ≤ subtreeLength records bytes 0+24 ∨ output.bytes < subtreeLength records bytes 0+24) :=
          fun h => h.elim over short
        simp only [if_neg over, if_neg short, if_neg yes, encodeUpperSuccessTrace, encodeWriteTrace,
          encodeForwardTrace, encodeExitTrace, List.map_append, List.append_assoc]

def EncodeReadable (call : Call) (scratch : Region) (records : Array Record) (bytes : ByteArray) (a : Val) : Prop :=
  (call.inputReadable a ∨ call.headerReadable a) ∨
    (∃ sizes, rlp_measure records bytes scratch.bytes = .ok sizes ∧ writtenSlotRange scratch.base 0 records.size a)

set_option maxHeartbeats 2200000 in
theorem encode_body_ranges {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray} {m : Memory}
    (code : Region)
    (valid : (Call.encode items data scratch output iOff dOff records bytes).valid m) :
    let call := Call.encode items data scratch output iOff dOff records bytes
    TraceRanges (EncodeReadable call scratch records bytes) output.Contains
      (encodeBodyShape code output items.base data.base scratch.base iOff dOff scratch.bytes records bytes) := by
  let c := Call.encode items data scratch output iOff dOff records bytes
  let read := EncodeReadable c scratch records bytes
  let root := subtreeLength records bytes 0
  have wf := valid.1.2.2.1
  have statusBlock : TraceRanges read output.Contains (encodeStatusShape code.base) := TraceRanges.of_eq rfl rfl
  have carryBlock {sizes : Array Nat} (done : rlp_measure records bytes scratch.bytes = .ok sizes) :
      TraceRanges read output.Contains (encodeCarryShape code.base scratch.base) := by
    constructor
    · intro a h
      have known : a ∈ (Access.mk .read (scratch.base+8) 8).addresses := by
        simpa [encodeCarryShape, traceReads, traceMark, Event.public] using h
      obtain ⟨j, hj, eq⟩ := lanes_of_addresses known
      have slot : writtenSlotRange scratch.base 0 records.size a := by
        refine ⟨0, Nat.le_refl _, wf.nonempty, j, hj, ?_⟩
        rw [eq]
        change scratch.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 j = _
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]
      exact .inr ⟨sizes, done, slot⟩
    · simp [encodeCarryShape, traceWrites, traceMark, Event.public]
  have capBlock : TraceRanges read output.Contains (encodeCapacityShape code.base output.base output.bytes) := by
    constructor
    · intro a h
      have known : a ∈ (Access.mk .read output.base 8).addresses := by
        unfold encodeCapacityShape at h
        split at h <;> simpa [traceReads, traceMark, Event.public] using h
      obtain ⟨j, hj, rfl⟩ := lanes_of_addresses known
      have sub : (Region.mk output.base 8).Valid := by
        have v := valid.2.1
        have room := valid.2.2.2.1
        unfold Region.Valid at v ⊢
        dsimp only
        omega
      exact .inl (.inr (.inr (code_address sub hj)))
    · intro a h
      unfold encodeCapacityShape at h
      split at h <;> simp [traceWrites, traceMark, Event.public] at h
  have finalBlock (exit : EncoderExit) : TraceRanges read output.Contains (encodeFinalShape code.base exit) := by
    cases exit <;> exact TraceRanges.of_eq rfl rfl
  unfold encodeBodyShape
  apply TraceRanges.append statusBlock
  cases success : rlp_measure records bytes scratch.bytes with
  | error e => exact TraceRanges.of_eq rfl rfl
  | ok ns =>
    dsimp only
    apply TraceRanges.append (carryBlock success)
    by_cases over : wordLimit ≤ root+24
    · rw [if_pos over]
      exact finalBlock .overflow
    · rw [if_neg over]
      apply TraceRanges.append capBlock
      by_cases short : output.bytes < root+24
      · rw [if_pos short]
        exact finalBlock .capacity
      · rw [if_neg short]
        have room : 24+root ≤ output.bytes := by omega
        have fit : 24+root < wordLimit := by omega
        obtain ⟨enough, _⟩ := successful_measure_sizes success
        obtain ⟨_, size⟩ := encode_stream wf scratch.bytes output.bytes enough fit room
        have total : 24+encodedLength records bytes records.size ≤ output.bytes := by rwa [encodedLength, size]
        rw [List.append_assoc, List.append_assoc]
        apply TraceRanges.append
        · constructor
          · simp [encodeHeaderShape, traceReads, traceMark, Event.public]
          · intro a written
            have words : a ∈ (Access.mk .write (output.base+8) 8).addresses ∨
                a ∈ (Access.mk .write (output.base+16) 8).addresses := by
              simpa [encodeHeaderShape, traceWrites, traceMark, Event.public] using written
            rcases words with lane | lane
            · obtain ⟨j,hj,rfl⟩ := lanes_of_addresses lane
              change output.Contains (output.base+BitVec.ofNat 64 8+BitVec.ofNat 64 j)
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact code_address valid.2.1 (by omega)
            · obtain ⟨j,hj,rfl⟩ := lanes_of_addresses lane
              change output.Contains (output.base+BitVec.ofNat 64 16+BitVec.ofNat 64 j)
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact code_address valid.2.1 (by omega)
        · apply TraceRanges.append
          · constructor
            · intro a h
              have lanes : a ∈ (Access.mk .read (items.base+8) 8).addresses ∨
                  a ∈ (Access.mk .read (items.base+16) 8).addresses ∨
                  a ∈ (Access.mk .read (data.base+8) 8).addresses := by
                simpa [encodeInitShape, traceReads, traceMark, Event.public] using h
              have inputWord {r : Region} (fromInput : r = items ∨ r = data) (within : 24 ≤ r.bytes)
                  (validR : r.Valid) (off : Nat) (room : off+8 ≤ 24) (a : Val)
                  (h : a ∈ (Access.mk .read (r.base+BitVec.ofNat 64 off) 8).addresses) : c.inputReadable a := by
                obtain ⟨j,hj,rfl⟩ := lanes_of_addresses h
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                have v : (Region.mk r.base 24).Valid := by unfold Region.Valid at *; dsimp only; omega
                have inside := code_address v (show off+j < 24 by omega)
                rcases fromInput with eq | eq <;> subst r
                · exact .inl (.inl inside)
                · exact .inr (.inl inside)
              have itemRoom : 24 ≤ items.bytes := by
                have := valid.1.1.1.2.1
                have := valid.1.1.1.2.2.2.1
                omega
              have dataRoom : 24 ≤ data.bytes := by
                have := valid.1.2.1.1.2.1
                have := valid.1.2.1.1.2.2.2.1
                omega
              rcases lanes with lane | lane | lane
              · exact .inl (.inl (inputWord (.inl rfl) itemRoom valid.1.1.1.1.1 8 (by decide) a lane))
              · exact .inl (.inl (inputWord (.inl rfl) itemRoom valid.1.1.1.1.1 16 (by decide) a lane))
              · exact .inl (.inl (inputWord (.inr rfl) dataRoom valid.1.2.1.1.1.1 8 (by decide) a lane))
            · simp [encodeInitShape, traceWrites, traceMark, Event.public]
          · apply TraceRanges.append
            · apply (forward_trace_ranges code valid (i := 0) (n := records.size) (by omega)
                (by change root < wordLimit; omega) total).weaken
              · intro a ah
                rcases ah with input | slot
                · exact .inl (.inl input)
                · exact .inr ⟨ns, success, slot⟩
              · exact fun _ h => h
            · exact finalBlock .success

end Rlp.X86_64
