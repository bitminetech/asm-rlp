import RlpProofs.ARM64.EncodeSizeTrace
import RlpProofs.ARM64.ProtectedAccessTrace

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event Placement StackAccess)
open Crypto.Baseline (Region)

private theorem range8_region {r : Region} {offset : Nat}
    (valid : r.Valid) (space : offset + 8 ≤ r.bytes) {a : Addr}
    (member : a ∈ measureByteRange (r.base + BitVec.ofNat 64 offset) 8) :
    r.Contains a := by
  obtain ⟨lane, width, rfl⟩ := measure_range_member member
  exact caller_region_contains_offset r valid _ (by omega)

private theorem frame_offset8 (stack : Region) (fits : stack.bytes = 32)
    (valid : stack.Valid) {a : Addr}
    (member : a ∈ measureByteRange stack.base 8 ++ measureByteRange (stack.base + 8#64) 8 ++
      measureByteRange (stack.base + 16#64) 8 ++ measureByteRange (stack.base + 24#64) 8) :
    stack.Contains a := by
  simp only [List.mem_append, or_assoc] at member
  rcases member with h | h | h | h
  · exact range8_region (offset := 0) valid (by omega)
      (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h)
  · exact range8_region (offset := 8) valid (by omega) h
  · exact range8_region (offset := 16) valid (by omega) h
  · exact range8_region (offset := 24) valid (by omega) h

private theorem entry_writes (base sp frame : Addr) :
    (encodeSizeEntryEvents base sp frame).flatMap (·.writes) =
      measureByteRange frame 8 ++ measureByteRange (frame + 8#64) 8 ++
      measureByteRange (frame + 16#64) 8 ++ measureByteRange (frame + 24#64) 8 := by
  simp only [encodeSizeEntryEvents, encodeSizeSavePair, measureEvent, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc, BitVec.add_assoc]
  rfl

private theorem exit_reads (base sp frame : Addr) :
    (encodeSizeExitEvents base sp frame).flatMap (·.reads) =
      (measureByteRange (frame + 16#64) 8 ++ measureByteRange (frame + 24#64) 8) ++
      (measureByteRange frame 8 ++ measureByteRange (frame + 8#64) 8) := by
  simp only [encodeSizeExitEvents, encodeSizeRestorePair, measureEvent, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, BitVec.add_assoc]
  rfl

private theorem prologue_access (call : Call) (base sp : Addr) (stack : Region)
    (valid : stack.Valid) (size : stack.bytes = 32) :
    AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call stack) [] (encodeSizeEntryEvents base sp stack.base) := by
  apply AccessTrace.of_bounds
  · apply ReadsFrom.no_reads
    intro event member
    simp only [encodeSizeEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact .of_flatMap (entry_writes base sp stack.base)
      fun addr member => .inl (frame_offset8 stack size valid member)

private theorem epilogue_access (call : Call) (base sp : Addr) (stack : Region)
    (prior : List Addr) (kept : ∀ a ∈ (encodeSizeEntryEvents base sp stack.base).flatMap (·.writes), a ∈ prior) :
    AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call stack) prior (encodeSizeExitEvents base sp stack.base) := by
  apply AccessTrace.of_bounds
  · refine ReadsFrom.of_flatMap (exit_reads base sp stack.base) ?_
    intro a member
    apply Or.inr (kept a ?_)
    rw [entry_writes]
    simp only [List.mem_append] at member ⊢
    tauto
  · exact .of_flatMap (by rfl : (encodeSizeExitEvents base sp stack.base).flatMap (·.writes) = [])
      (by simp)

private theorem result_access (call : Call) (base frame : Addr) (stack scratch out : Region)
    {records : Array Record} {bytes : ByteArray} {prior : List Addr}
    (outValid : out.Valid) (outSize : out.bytes = 8) (outMut : out ∈ call.mutableRegions)
    (initialized : ¬(scratch.bytes < scratchSize records.size ∨ wordLimit ≤ subtreeLength records bytes 0) →
      ∀ a ∈ measureByteRange (scratch.base + 8#64) 8, a ∈ prior) :
    AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call stack) prior (encodeSizeResultEvents base frame scratch out.base records bytes) := by
  unfold encodeSizeResultEvents
  split
  · simp [AccessTrace, measureEvent]
  next reaches =>
    apply AccessTrace.of_bounds
    · refine ReadsFrom.of_flatMap ?_ (fun a member => .inr (initialized reaches a member))
      split <;> rfl
    · split
      · exact .of_flatMap (by rfl : (_ : List Event).flatMap (·.writes) = []) (by simp)
      · refine WritesTo.of_flatMap (addresses := measureByteRange out.base 8) rfl ?_
        intro a member
        exact .inr ⟨out, outMut, range8_region (offset := 0) outValid (by omega)
          (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using member)⟩

/-- The wrapper's observed loads use ABI headers or bytes previously recorded
as initialized, including the scratch root slot and all four saved registers. -/
theorem encode_size_access
    {items data scratch output stack : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {s t : Arm64.State} {base sp : Addr}
    {middle : List Event}
    (wf : WellFormed records bytes) (stackValid : stack.Valid) (stackSize : stack.bytes = 32)
    (outputValid : output.Valid) (outputSize : output.bytes = 8)
    (measureAccess : AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
      scratch.Contains [] middle)
    {P : Addr → Prop} (measureEffects : MeasurePublicWriteEffects P scratch records bytes s t middle) :
    let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
    let pre := encodeSizeEntryEvents base sp stack.base
    let result := encodeSizeResultEvents base stack.base scratch output.base records bytes
    let exit := encodeSizeExitEvents base sp stack.base
    AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call stack) [] (((pre ++ middle) ++ result) ++ exit) := by
  let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
  let pre := encodeSizeEntryEvents base sp stack.base
  let result := encodeSizeResultEvents base stack.base scratch output.base records bytes
  let exit := encodeSizeExitEvents base sp stack.base
  let Read := fun a => call.inputReadable a ∨ call.headerReadable a
  have preAccess := prologue_access call base sp stack stackValid stackSize
  have bodyAccess : AccessTrace Read (wrapperWritable call stack) [] middle :=
    measureAccess.mono (fun _ h => h) fun a h => .inr ⟨scratch, by simp [call, Call.mutableRegions], h⟩
  have combined : AccessTrace Read (wrapperWritable call stack) [] (pre ++ middle) :=
    preAccess.append (bodyAccess.prior_mono (by simp))
  have rootInitialized
      (reached : ¬(scratch.bytes < scratchSize records.size ∨ wordLimit ≤ subtreeLength records bytes 0))
      (a : Addr) (member : a ∈ measureByteRange (scratch.base + 8#64) 8) :
      a ∈ ((pre ++ middle).flatMap (·.writes)) ++ [] := by
    have short : ¬scratch.bytes < scratchSize records.size := fun h => reached (.inl h)
    have over : ¬wordLimit ≤ subtreeLength records bytes 0 := fun h => reached (.inr h)
    have fitAll i (inside : i < records.size) : subtreeLength records bytes i < wordLimit :=
      Nat.lt_of_le_of_lt (subtree_le_root wf i inside) (Nat.lt_of_not_ge over)
    have cutoff : measureCallCutoff records bytes scratch.bytes = 0 := by
      rw [measureCallCutoff, if_neg short, cutoff_zero fitAll]
    obtain ⟨lane, fits, address⟩ := measure_range_member (offset := 8) member
    apply List.mem_append.mpr (.inl ?_)
    rw [List.flatMap_append]
    apply List.mem_append.mpr (.inr ((measureEffects.exactSlots a).2 ?_))
    rw [cutoff]
    exact ⟨0, Nat.le_refl _, wf.nonempty, lane, fits, by simpa using address⟩
  have postAccess : AccessTrace Read (wrapperWritable call stack) (((pre ++ middle).flatMap (·.writes)) ++ []) result :=
    result_access call base stack.base stack scratch output outputValid outputSize
      (by simp [call, Call.mutableRegions]) rootInitialized
  have full : AccessTrace Read (wrapperWritable call stack) [] ((pre ++ middle) ++ result) :=
    combined.append postAccess
  exact full.append (epilogue_access call base sp stack _ (by
    intro a member
    simp only [List.flatMap_append, List.mem_append, or_assoc]
    exact .inl member))

private theorem mid_stack_access {stack : Region} {event : Event} {rest : List Event}
    (sp : event.sp = stack.base) : StackAccess stack event rest := by
  simp [StackAccess, sp]

private theorem mid_stack_all {stack : Region} {middle rest : List Event}
    (all : ∀ e ∈ middle, e.sp = stack.base) (last : StackTrace stack rest) :
    StackTrace stack (middle ++ rest) := by
  induction middle with
  | nil => exact last
  | cons e later ih =>
    exact ⟨mid_stack_access (all e List.mem_cons_self),
      ih (fun f member => all f (List.mem_cons_of_mem _ member))⟩

/-- The frame is live from the first save through the second restore. -/
theorem encode_size_stack_trace {stack : Region} {middle body : List Event} {base sp : Addr}
    (size : stack.bytes = 32) (spTop : sp = stack.base + 32#64)
    (mid : ∀ e ∈ middle, e.sp = stack.base) (post : ∀ e ∈ body, e.sp = stack.base) :
    StackTrace stack (((encodeSizeEntryEvents base sp stack.base ++ middle) ++ body) ++
      encodeSizeExitEvents base sp stack.base) := by
  have topOffset : (sp - stack.base).toNat = 32 := by
    rw [spTop, BitVec.add_comm stack.base, BitVec.add_sub_cancel]
    rfl
  have last : StackTrace stack [measureEvent (base + 0x384#64) sp] := by
    simp [StackTrace, StackAccess, measureEvent, topOffset, size]
  simp only [encodeSizeEntryEvents, encodeSizeExitEvents, List.cons_append, List.nil_append, StackTrace]
  refine ⟨?_, mid_stack_access rfl, mid_stack_access rfl, mid_stack_access rfl,
    mid_stack_access rfl, mid_stack_access rfl, ?_⟩
  · have bottom : (stack.base - stack.base).toNat = 0 := by simp
    simp only [StackAccess, encodeSizeSavePair, measureEvent, topOffset, size,
      List.head?_cons, Option.map_some, Option.getD_some, bottom, Nat.min_zero,
      Nat.le_refl, Nat.zero_le, implies_true, and_self]
  · rw [List.append_assoc]
    apply mid_stack_all mid
    apply mid_stack_all post
    exact ⟨mid_stack_access rfl, mid_stack_access rfl, last⟩

theorem encode_size_result_stack {base frame : Addr} {scratch : Region} {out : Addr}
    {records : Array Record} {bytes : ByteArray} {event : Event}
    (member : event ∈ encodeSizeResultEvents base frame scratch out records bytes) :
    event.sp = frame := by
  unfold encodeSizeResultEvents at member
  split at member
  · have same := List.mem_singleton.mp member
    subst event
    rfl
  · split at member <;>
      simp only [encodeSizeCheckEvents, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at member
    · rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem encode_size_outer_site {base sp frame : Addr} {scratch : Region} {out : Addr}
    {records : Array Record} {bytes : ByteArray} {event : Event}
    (member : event ∈ encodeSizeEntryEvents base sp frame ∨
      event ∈ encodeSizeResultEvents base frame scratch out records bytes ∨ event ∈ encodeSizeExitEvents base sp frame) :
    ∃ off, 0x350 ≤ off ∧ off < 0x390 ∧ event.pc = base + BitVec.ofNat 64 off := by
  rcases member with before | result | exit
  · simp only [encodeSizeEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at before
    rcases before with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0x350, by decide, by decide, rfl⟩
    · exact ⟨0x354, by decide, by decide, rfl⟩
    · exact ⟨0x358, by decide, by decide, rfl⟩
    · exact ⟨0x35c, by decide, by decide, rfl⟩
    · exact ⟨0x360, by decide, by decide, rfl⟩
    · exact ⟨0x364, by decide, by decide, rfl⟩
  · unfold encodeSizeResultEvents at result
    split at result
    · have same := List.mem_singleton.mp result
      subst event
      exact ⟨0x368, by decide, by decide, rfl⟩
    · split at result <;> simp only [encodeSizeCheckEvents, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at result
      · rcases result with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0x368, by decide, by decide, rfl⟩
        · exact ⟨0x36c, by decide, by decide, rfl⟩
        · exact ⟨0x370, by decide, by decide, rfl⟩
        · exact ⟨0x374, by decide, by decide, rfl⟩
        · exact ⟨0x388, by decide, by decide, rfl⟩
        · exact ⟨0x38c, by decide, by decide, rfl⟩
      · rcases result with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0x368, by decide, by decide, rfl⟩
        · exact ⟨0x36c, by decide, by decide, rfl⟩
        · exact ⟨0x370, by decide, by decide, rfl⟩
        · exact ⟨0x374, by decide, by decide, rfl⟩
        · exact ⟨0x378, by decide, by decide, rfl⟩
  · simp only [encodeSizeExitEvents, List.mem_cons, List.not_mem_nil, or_false] at exit
    rcases exit with rfl | rfl | rfl
    · exact ⟨0x37c, by decide, by decide, rfl⟩
    · exact ⟨0x380, by decide, by decide, rfl⟩
    · exact ⟨0x384, by decide, by decide, rfl⟩

/-- The only nested instructions in the wrapper are the measured leaf's
retirements at its validated offsets. -/
theorem encode_size_calls {base frame : Addr} {state callee : Arm64.State} {middle : List Event}
    (start : state.pc = base + 0x350#64) (entry : callee.pc = base + 0x240#64)
    (measured : callsAndEffects .measure callee middle) (scratch : Region) (out : Addr)
    (records : Array Record) (bytes : ByteArray) :
    callsAndEffects .encodeSize state (((encodeSizeEntryEvents base state.sp frame ++ middle) ++
      encodeSizeResultEvents base frame scratch out records bytes) ++ encodeSizeExitEvents base state.sp frame) := by
  intro e member
  have sizeBase : state.pc - BitVec.ofNat 64 0x350 = base := by
    rw [start]
    exact BitVec.add_sub_cancel base 0x350#64
  have measureBase : callee.pc - BitVec.ofNat 64 0x240 = base := by
    rw [entry]
    exact BitVec.add_sub_cancel base 0x240#64
  change (0x350 ≤ (e.pc - (state.pc - BitVec.ofNat 64 0x350)).toNat ∧
    (e.pc - (state.pc - BitVec.ofNat 64 0x350)).toNat < 0x390) ∨
    ((Rlp.Baseline.Function.encodeSize = .encodeSize ∨ Rlp.Baseline.Function.encodeSize = .encode) ∧
     0x240 ≤ (e.pc - (state.pc - BitVec.ofNat 64 0x350)).toNat ∧
    (e.pc - (state.pc - BitVec.ofNat 64 0x350)).toNat < 0x348)
  rw [sizeBase]
  by_cases leaf : e ∈ middle
  · have atLeaf := measured e leaf
    change (0x240 ≤ (e.pc - (callee.pc - BitVec.ofNat 64 0x240)).toNat ∧
      (e.pc - (callee.pc - BitVec.ofNat 64 0x240)).toNat < 0x348) ∨
      ((Rlp.Baseline.Function.measure = .encodeSize ∨ Rlp.Baseline.Function.measure = .encode) ∧ _) at atLeaf
    rw [measureBase] at atLeaf
    exact .inr ⟨.inl rfl, by simpa using atLeaf⟩
  · have outer : e ∈ encodeSizeEntryEvents base state.sp frame ∨
        e ∈ encodeSizeResultEvents base frame scratch out records bytes ∨ e ∈ encodeSizeExitEvents base state.sp frame := by
      simp only [List.mem_append, or_assoc] at member
      rcases member with first | nested | body | exit
      · exact .inl first
      · exact (leaf nested).elim
      · exact .inr (.inl body)
      · exact .inr (.inr exit)
    obtain ⟨off, startOff, endOff, address⟩ := encode_size_outer_site outer
    left
    rw [address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨startOff, endOff⟩

theorem encode_size_entry_writes (base sp : Addr) (stack : Region) (valid : stack.Valid) (size : stack.bytes = 32) :
    WritesTo (encodeSizeEntryEvents base sp stack.base) stack.Contains :=
  .of_flatMap (entry_writes base sp stack.base) (fun a h => frame_offset8 stack size valid h)

theorem encode_size_exit_writes (base sp frame : Addr) :
    WritesTo (encodeSizeExitEvents base sp frame) (fun _ => False) :=
  .of_flatMap (by rfl : (encodeSizeExitEvents base sp frame).flatMap (·.writes) = []) (by simp)

theorem encode_size_compute_writes (base frame : Addr) (scratch output : Region)
    (valid : output.Valid) (size : output.bytes = 8) (records : Array Record) (bytes : ByteArray) :
    WritesTo (encodeSizeResultEvents base frame scratch output.base records bytes)
      (fun addr => ∃ length, rlp_encode_size records bytes scratch.bytes = .ok length ∧ output.Contains addr) := by
  unfold encodeSizeResultEvents
  split
  · exact .of_flatMap (by rfl : (_ : List Event).flatMap (·.writes) = []) (by simp)
  next live =>
    split
    · exact .of_flatMap (by rfl : (_ : List Event).flatMap (·.writes) = []) (by simp)
    next fits =>
      have enough : scratchSize records.size ≤ scratch.bytes := by
        by_contra tooSmall
        exact live (.inl (Nat.lt_of_not_ge tooSmall))
      have result := encode_size_exact records bytes scratch.bytes enough
      change rlp_encode_size records bytes scratch.bytes =
        (if wordLimit ≤ 24 + subtreeLength records bytes 0 then .error .lengthOverflow
          else .ok (24 + subtreeLength records bytes 0)) at result
      rw [if_neg (by omega)] at result
      refine WritesTo.of_flatMap (addresses := measureByteRange output.base 8) rfl ?_
      intro addr member
      exact ⟨_, result, range8_region (offset := 0) valid (by omega)
        (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using member)⟩

end Rlp.ARM64
