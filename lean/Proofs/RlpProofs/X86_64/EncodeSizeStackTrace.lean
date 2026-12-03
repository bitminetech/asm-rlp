import RlpProofs.X86_64.EncodeSizeFinish

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

def StackTrace (stack : Region) : List Rlp.Baseline.Event → Prop
  | [] => True
  | event :: rest => StackAccess stack event rest ∧ StackTrace stack rest

private theorem stack_delta (base : Val) {offset : Nat} (small : offset < 2 ^ 64) :
    (base + BitVec.ofNat 64 offset - base).toNat = offset := by
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem sp_offset {stack : Region} (delta : Nat) (possible : delta ≤ 32) :
    stack.base + (32 : Val) - BitVec.ofNat 64 delta = stack.base + BitVec.ofNat 64 (32 - delta) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  apply congrArg (stack.base + ·)
  apply BitVec.eq_of_toNat_eq
  have sub : ((32 : Val) + -BitVec.ofNat 64 delta) = (32 : Val) - BitVec.ofNat 64 delta := by
    rw [BitVec.sub_eq_add_neg]
  have small : delta < 2 ^ 64 := by omega
  have bound : BitVec.ofNat 64 delta ≤ (32 : Val) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact possible
  rw [sub, BitVec.toNat_sub_of_le bound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 - delta < 2 ^ 64)]
  rfl

private theorem single_data_lanes (base sp : Val) (offset width : Nat) (access : Access)
    (dataOnly : access.kind ≠ .fetch) :
    let event := (stackEvent sp (traceMark base offset width [access])).public
    event.reads ++ event.writes = access.addresses := by
  cases access with
  | mk kind addr size =>
    cases kind <;> simp_all [Event.public, stackEvent, traceMark]

private theorem no_data_lanes (base sp : Val) (offset width : Nat) :
    let event := (stackEvent sp (traceMark base offset width)).public
    event.reads ++ event.writes = [] := rfl

private theorem stack_access_no_data {stack : Region} {event : Rlp.Baseline.Event} {tail : List Rlp.Baseline.Event}
    (sp : (event.sp - stack.base).toNat ≤ stack.bytes) (none : event.reads ++ event.writes = []) :
    StackAccess stack event tail := by
  refine ⟨sp, ?_⟩
  rw [none]
  simp

private theorem stack_access_outside {stack : Region} {event : Rlp.Baseline.Event}
    {tail : List Rlp.Baseline.Event} (sp : (event.sp - stack.base).toNat ≤ stack.bytes)
    (outside : ∀ a ∈ event.reads ++ event.writes, ¬ stack.Contains a) :
    StackAccess stack event tail :=
  ⟨sp, fun a member inside => False.elim (outside a member inside)⟩

private theorem stack_access_at_base {stack : Region} {event : Rlp.Baseline.Event}
    {tail : List Rlp.Baseline.Event} (sp : event.sp = stack.base) :
    StackAccess stack event tail := by
  unfold StackAccess
  rw [sp, BitVec.sub_self]
  simp

private theorem stack_access_slot {stack : Region} {event : Rlp.Baseline.Event}
    {tail : List Rlp.Baseline.Event} {offset before : Nat}
    (sp : (event.sp - stack.base).toNat = before) (within : before ≤ stack.bytes)
    (slot : event.reads ++ event.writes = (Access.mk .read (stack.base + BitVec.ofNat 64 offset) 8).addresses)
    (field : offset + 8 ≤ stack.bytes) (valid : stack.Valid)
    (order : min before ((tail.head?.map fun next => (next.sp - stack.base).toNat).getD stack.bytes) ≤ offset) :
    StackAccess stack event tail := by
  refine ⟨sp ▸ within, ?_⟩
  intro a member _
  rw [slot] at member
  obtain ⟨lane, bounded, rfl⟩ := List.mem_map.mp member
  have range : lane < 8 := List.mem_range.mp bounded
  have endBound : stack.base.toNat + stack.bytes ≤ 2 ^ 64 := valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, stack_delta stack.base (by omega), sp]
  omega

theorem stack_trace_middle {stack : Region} {inner suffix : List Rlp.Baseline.Event}
    (sp : ∀ event ∈ inner, event.sp = stack.base)
    (remaining : StackTrace stack suffix) : StackTrace stack (inner ++ suffix) := by
  induction inner with
  | nil => exact remaining
  | cons event tail ih =>
    exact ⟨stack_access_at_base (sp event List.mem_cons_self),
      ih (fun e member => sp e (List.mem_cons_of_mem _ member))⟩

private theorem slot_word {stack : Region} (base : Val) (offset width sp word : Nat)
    (kind : AccessKind) (notFetch : kind ≠ .fetch) :
    ((stackEvent (stack.base + BitVec.ofNat 64 sp)
      (traceMark base offset width [⟨kind, stack.base + BitVec.ofNat 64 word, 8⟩])).public.reads ++
     (stackEvent (stack.base + BitVec.ofNat 64 sp)
      (traceMark base offset width [⟨kind, stack.base + BitVec.ofNat 64 word, 8⟩])).public.writes) =
      (Access.mk .read (stack.base + BitVec.ofNat 64 word) 8).addresses :=
  single_data_lanes _ _ _ _ _ notFetch

private theorem cursor_bound {stack : Region} (base : Val) (off width sp : Nat)
    (data : List Access) (small : sp < 2 ^ 64) (fits : sp ≤ stack.bytes) :
    ((stackEvent (stack.base + BitVec.ofNat 64 sp) (traceMark base off width data)).public.sp -
      stack.base).toNat ≤ stack.bytes := by
  change (stack.base + BitVec.ofNat 64 sp - stack.base).toNat ≤ _
  simpa only [stack_delta stack.base small] using fits

private theorem wrapper_return_stack (base : Val) {stack : Region}
    (bytes : stack.bytes = 40) (valid : stack.Valid) :
    StackTrace stack ((encodeSizeReturnTrace base (stack.base + 8)).map Event.public) := by
  have plus8 : stack.base + (8 : Val) + 8 = stack.base + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc]
    rfl
  have plus16 : stack.base + (8 : Val) + 16 = stack.base + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc]
    rfl
  have plus24 : stack.base + (8 : Val) + 24 = stack.base + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc]
    rfl
  simp only [encodeSizeReturnTrace, plus8, plus16, plus24, List.map_cons, List.map_nil, StackTrace]
  refine ⟨stack_access_no_data (cursor_bound base 0x38b 4 8 [] (by decide) (by omega))
    (no_data_lanes _ _ _ _), ?_, ?_, ?_, trivial⟩
  · exact stack_access_slot (stack_delta stack.base (by decide +kernel : 16 < 2 ^ 64))
      (by omega) (slot_word base 0x38f 1 16 16 .read (by decide)) (by omega) valid (Nat.min_le_left ..)
  · exact stack_access_slot (stack_delta stack.base (by decide +kernel : 24 < 2 ^ 64))
      (by omega) (slot_word base 0x390 1 24 24 .read (by decide)) (by omega) valid (Nat.min_le_left ..)
  · exact stack_access_slot (stack_delta stack.base (by decide +kernel : 32 < 2 ^ 64))
      (by omega) (slot_word base 0x391 1 32 32 .read (by decide)) (by omega) valid (Nat.min_le_left ..)

theorem wrapper_failure_stack (base : Val) {stack : Region} (bytes : stack.bytes = 40) (valid : stack.Valid) :
    StackTrace stack ((encodeSizeStatusTrace base (stack.base + 8) ++
      encodeSizeReturnTrace base (stack.base + 8)).map Event.public) := by
  simp only [List.map_append, encodeSizeStatusTrace, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, StackTrace]
  exact ⟨stack_access_no_data (cursor_bound base 0x371 3 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    stack_access_no_data (cursor_bound base 0x374 2 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    wrapper_return_stack base bytes valid⟩

theorem wrapper_success_stack (base scratch output : Val) (root : Nat) {stack : Region}
    (bytes : stack.bytes = 40) (valid : stack.Valid)
    (outsideScratch : ∀ a ∈ (Access.mk .read (scratch + 8) 8).addresses, ¬ stack.Contains a)
    (outsideOutput : ∀ a ∈ (Access.mk .write output 8).addresses, ¬ stack.Contains a) :
    StackTrace stack ((encodeSizeSuccessTrace base (stack.base + 8) scratch output root).map Event.public) := by
  unfold encodeSizeSuccessTrace encodeSizeCalculationTrace
  have after : StackTrace stack
      (((if wordLimit ≤ root + 24 then [encodeSizeOverflowEvent base (stack.base + 8)]
        else encodeSizeStoreTrace base (stack.base + 8) output) ++
        encodeSizeReturnTrace base (stack.base + 8)).map Event.public) := by
    by_cases overflow : wordLimit ≤ root + 24
    · rw [if_pos overflow]
      exact ⟨stack_access_no_data (cursor_bound base 0x386 5 8 [] (by decide) (by omega))
        (no_data_lanes _ _ _ _), wrapper_return_stack base bytes valid⟩
    · rw [if_neg overflow]
      refine ⟨stack_access_outside (cursor_bound base 0x380 4 8 [⟨.write, output, 8⟩] (by decide) (by omega)) ?_,
        stack_access_no_data (cursor_bound base 0x384 2 8 [] (by decide) (by omega))
          (no_data_lanes _ _ _ _), wrapper_return_stack base bytes valid⟩
      intro a member
      apply outsideOutput a
      rwa [single_data_lanes base (stack.base + 8) 0x380 4 ⟨.write, output, 8⟩ (by intro h; cases h)] at member
  refine ⟨stack_access_no_data (cursor_bound base 0x371 3 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    stack_access_no_data (cursor_bound base 0x374 2 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    stack_access_outside (cursor_bound base 0x376 4 8 [⟨.read, scratch + 8, 8⟩] (by decide) (by omega)) ?_,
    stack_access_no_data (cursor_bound base 0x37a 4 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    stack_access_no_data (cursor_bound base 0x37e 2 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    after⟩
  intro a member
  apply outsideScratch a
  rwa [single_data_lanes base (stack.base + 8) 0x376 4 ⟨.read, scratch + 8, 8⟩ (by intro h; cases h)] at member

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1700000 in
theorem wrapper_prologue_stack (base : Val) {stack : Region} (bytes : stack.bytes = 40) (valid : stack.Valid)
    {trail : List Event} {first : Event} {later : List Event} (started : trail = first :: later)
    (low : first.sp = stack.base) (rest : StackTrace stack (trail.map Event.public)) :
    StackTrace stack ((encodeSizePrologueTrace base (stack.base + 32) ++ trail).map Event.public) := by
  have sub8 : stack.base + (32 : Val) - 8 = stack.base + BitVec.ofNat 64 24 := sp_offset 8 (by decide)
  have sub16 : stack.base + (32 : Val) - 16 = stack.base + BitVec.ofNat 64 16 := sp_offset 16 (by decide)
  have sub24 : stack.base + (32 : Val) - 24 = stack.base + BitVec.ofNat 64 8 := sp_offset 24 (by decide)
  have sub32 : stack.base + (32 : Val) - 32 = stack.base + BitVec.ofNat 64 0 := sp_offset 32 (by decide)
  simp only [encodeSizePrologueTrace, sub8, sub16, sub24, sub32, List.cons_append, List.nil_append,
    List.map_cons, StackTrace]
  refine ⟨?_, ?_,
    stack_access_no_data (cursor_bound base 0x362 4 16 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    stack_access_no_data (cursor_bound base 0x366 3 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    stack_access_no_data (cursor_bound base 0x369 3 8 [] (by decide) (by omega)) (no_data_lanes _ _ _ _),
    ?_, rest⟩
  · refine stack_access_slot (stack_delta stack.base (by decide +kernel : 32 < 2 ^ 64))
      (by rw [bytes]; decide) (slot_word base 0x360 1 32 24 .write (by decide)) (by rw [bytes]; decide) valid ?_
    change min 32 ((stack.base + BitVec.ofNat 64 24 - stack.base).toNat) ≤ 24
    rw [stack_delta stack.base (by decide +kernel : 24 < 2 ^ 64)]
    exact Nat.min_le_right ..
  · refine stack_access_slot (stack_delta stack.base (by decide +kernel : 24 < 2 ^ 64))
      (by rw [bytes]; decide) (slot_word base 0x361 1 24 16 .write (by decide)) (by rw [bytes]; decide) valid ?_
    change min 24 ((stack.base + BitVec.ofNat 64 16 - stack.base).toNat) ≤ 16
    rw [stack_delta stack.base (by decide +kernel : 16 < 2 ^ 64)]
    exact Nat.min_le_right ..
  · refine stack_access_slot (stack_delta stack.base (by decide +kernel : 8 < 2 ^ 64))
      (by rw [bytes]; decide) (slot_word base 0x36c 5 8 0 .write (by decide)) (by rw [bytes]; decide) valid ?_
    rw [started]
    change min 8 ((first.sp - stack.base).toNat) ≤ 0
    rw [low, BitVec.sub_self]
    decide

end Rlp.X86_64
