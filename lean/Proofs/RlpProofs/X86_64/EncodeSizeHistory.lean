import RlpProofs.X86_64.EncodeSizeFinish

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem traceInitialized_attach {initial written : Val → Prop} {head tail : List Event}
    (first : TraceInitialized initial written head)
    (later : TraceInitialized initial (fun a => written a ∨ a ∈ traceWrites head) tail) :
    TraceInitialized initial written (head ++ tail) := by
  induction head generalizing written with
  | nil => exact later.mono fun a prior => prior.resolve_right List.not_mem_nil
  | cons event rest ih =>
    exact ⟨first.1, ih first.2 (later.mono (fun a earlier => by
      rcases earlier with prior | step
      · exact .inl (.inl prior)
      · rcases List.mem_append.mp step with here | next
        · exact .inl (.inr here)
        · exact .inr next))⟩

@[simp] private theorem stackEvent_reads (sp : Val) (event : Event) :
    (stackEvent sp event).public.reads = event.public.reads := rfl

@[simp] private theorem stackEvent_writes (sp : Val) (event : Event) :
    (stackEvent sp event).public.writes = event.public.writes := rfl

@[simp] private theorem mapped_writes (sp : Val) (events : List Event) :
    traceWrites (events.map (stackEvent sp)) = traceWrites events := by
  induction events with
  | nil => rfl
  | cons event later ih => simp [traceWrites] at ih ⊢; exact ih

def initializedWord (base : Val) : List Val := (Access.mk .read base 8).addresses

private theorem root_store_in_shape (base items data scratch stack : Val)
    {records : Array Record} {bytes : ByteArray} (wf : WellFormed records bytes)
    (fits : subtreeLength records bytes 0 < wordLimit) {count : Nat}
    (positive : 0 < count) (bound : count ≤ records.size) :
    ∀ a ∈ initializedWord scratch,
      a ∈ traceWrites (measureReverseShape base items data scratch stack records bytes count) := by
  induction count with
  | zero => contradiction
  | succ index ih =>
    rw [measureReverseShape]
    have fitting : subtreeLength records bytes index < wordLimit :=
      Nat.lt_of_le_of_lt (subtree_le_root wf index (by omega)) fits
    rw [if_neg (Nat.not_le.mpr fitting)]
    intro a member
    rw [traceWrites_append]
    apply List.mem_append_right
    rw [traceWrites_append]
    cases index with
    | zero =>
      apply List.mem_append_left
      have same : traceWrites (measureStoreShape base scratch 0) = initializedWord scratch := by
        simp [traceWrites, measureStoreShape, traceMark, Event.public, initializedWord, Access.addresses,
          BitVec.add_zero]
      rwa [same]
    | succ index =>
      exact List.mem_append_right _ (ih (by omega) (by omega) a member)

theorem encode_size_measured_root_written (base items data scratch stack : Val)
    (itemOffset dataOffset capacity : Nat) {records : Array Record} {bytes : ByteArray}
    {sizes : Array Nat} (wf : WellFormed records bytes)
    (success : rlp_measure records bytes capacity = .ok sizes) :
    ∀ a ∈ initializedWord (scratch + 8),
      a ∈ traceWrites ((measureCallShape base items data scratch stack itemOffset dataOffset capacity
        records bytes).map (stackEvent stack)) := by
  have enough : scratchSize records.size ≤ capacity := by
    by_cases short : capacity < scratchSize records.size
    · rw [measure_short records bytes capacity short] at success
      contradiction
    · exact Nat.le_of_not_gt short
  have fits : subtreeLength records bytes 0 < wordLimit := by
    by_cases overflow : wordLimit ≤ subtreeLength records bytes 0
    · have tooBig : wordLimit ≤ (lengths records bytes)[0]?.getD 0 := overflow
      rw [measure_sufficient records bytes capacity enough, if_pos tooBig] at success
      contradiction
    · exact Nat.lt_of_not_ge overflow
  intro a read
  rw [mapped_writes, measureCallShape, if_neg (Nat.not_lt.mpr enough)]
  simp only [traceWrites_append, List.mem_append]
  apply Or.inr
  exact List.mem_append_right _
    (root_store_in_shape base _ _ _ _ wf fits wf.nonempty (Nat.le_refl _) a read)

private theorem word_from_region {base a : Val} (within : (Region.mk base 8).Contains a) :
    a ∈ initializedWord base := by
  obtain ⟨low, high⟩ := within
  change base.toNat ≤ a.toNat at low
  change a.toNat < base.toNat + 8 at high
  apply List.mem_map.mpr
  refine ⟨a.toNat - base.toNat, List.mem_range.mpr (show a.toNat - base.toNat < 8 by omega), ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat - base.toNat < 2 ^ 64),
    Nat.add_sub_of_le low, Nat.mod_eq_of_lt a.isLt]

private theorem prefix_write_words (base sp : Val) :
    traceWrites (encodeSizePrologueTrace base sp) =
      initializedWord (sp - 8) ++ initializedWord (sp - 16) ++ initializedWord (sp - 32) := by
  simp [traceWrites, encodeSizePrologueTrace, traceMark, stackEvent, Event.public, initializedWord, Access.addresses]

private theorem return_read_words (base sp : Val) :
    traceReads (encodeSizeReturnTrace base sp) =
      initializedWord (sp + 8) ++ initializedWord (sp + 16) ++ initializedWord (sp + 24) := by
  simp [traceReads, encodeSizeReturnTrace, traceMark, stackEvent, Event.public, initializedWord]

private theorem address_delta (sp : Val) (n d : Nat)
    (eq : -(24 : Val) + BitVec.ofNat 64 n = -BitVec.ofNat 64 d) :
    sp - 24 + BitVec.ofNat 64 n = sp - BitVec.ofNat 64 d := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, eq]

private theorem wrapper_return_ready
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encodeSize call place authority before) :
    ∀ a ∈ traceReads (encodeSizeReturnTrace place.code.base (before.regs.get .rsp - 24)),
      entryReadable call place a ∨ a ∈ traceWrites
        (encodeSizePrologueTrace place.code.base (before.regs.get .rsp)) := by
  rw [return_read_words, prefix_write_words]
  let sp := before.regs.get .rsp
  have p : sp - (24 : Val) + 8 = sp - 16 := address_delta sp 8 16 (by decide +kernel)
  have b : sp - (24 : Val) + 16 = sp - 8 := address_delta sp 16 8 (by decide +kernel)
  have ip : sp - (24 : Val) + 24 = sp := by
    calc
      _ = sp - BitVec.ofNat 64 0 := address_delta sp 24 0 (by decide +kernel)
      _ = sp := BitVec.sub_zero sp
  change ∀ a ∈ initializedWord (sp - 24 + 8) ++ initializedWord (sp - 24 + 16) ++
    initializedWord (sp - 24 + 24), _
  rw [p, b, ip]
  intro a member
  simp only [List.mem_append] at member ⊢
  rcases member with (p | b) | ret
  · exact .inr (.inl (.inr p))
  · exact .inr (.inl (.inl b))
  · have native := entry.2.2.2.2
    have lane : a ∈ initializedWord place.callerLink.base := by
       simpa only [native.linkBase] using ret
    obtain ⟨off, inside, rfl⟩ := List.mem_map.mp lane
    exact .inl (.inr (.inr (code_address entry.2.2.1.2.2.1 (by
      rw [native.linkSize]
      exact List.mem_range.mp inside))))

private theorem success_reads (base sp scratch output : Val) (root : Nat) :
    traceReads (encodeSizeSuccessTrace base sp scratch output root) =
      initializedWord (scratch + 8) ++ traceReads (encodeSizeReturnTrace base sp) := by
  unfold encodeSizeSuccessTrace encodeSizeCalculationTrace
  rw [traceReads_append, traceReads_append, traceReads_append]
  by_cases overflow : wordLimit ≤ root + 24
  · rw [if_pos overflow]
    simp [encodeSizeStatusTrace, encodeSizeAddTrace, encodeSizeOverflowEvent, traceReads, Event.public,
      traceMark, stackEvent, initializedWord]
  · rw [if_neg overflow]
    simp [encodeSizeStatusTrace, encodeSizeAddTrace, encodeSizeStoreTrace, traceReads, Event.public,
      traceMark, stackEvent, initializedWord]

private theorem failure_reads (base sp : Val) :
    traceReads (encodeSizeStatusTrace base sp ++ encodeSizeReturnTrace base sp) =
      traceReads (encodeSizeReturnTrace base sp) := by
  rw [traceReads_append]
  simp [encodeSizeStatusTrace, traceReads, Event.public, traceMark, stackEvent]

set_option maxRecDepth 12000 in
/-- Every load in the combined wrapper has a caller grant or an earlier
native write, including the pushed nested return and the root scratch slot. -/
theorem encode_size_history
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu} {inner rest : List Event}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before)
    (inv : TraceInitialized
      (entryReadable (.measure items data scratch itemOffset dataOffset records bytes) (encodeSizeMeasurePlace place))
      (fun _ => False) inner)
    (suffix : ∀ a ∈ traceReads rest,
      entryReadable (.encodeSize items data scratch output itemOffset dataOffset records bytes) place a ∨
      a ∈ traceWrites (encodeSizePrologueTrace place.code.base (before.regs.get .rsp)) ∨
      a ∈ traceWrites inner) :
    TraceInitialized (entryReadable (.encodeSize items data scratch output itemOffset dataOffset records bytes) place)
      (fun _ => False) (encodeSizePrologueTrace place.code.base (before.regs.get .rsp) ++ (inner ++ rest)) := by
  let head := encodeSizePrologueTrace place.code.base (before.regs.get .rsp)
  have noReads : traceReads head = [] := by
    simp [head, traceReads, encodeSizePrologueTrace, Event.public, traceMark, stackEvent]
  apply TraceInitialized.prepend
  · intro a impossible
    change a ∈ traceReads head at impossible
    rw [noReads] at impossible
    exact False.elim (List.not_mem_nil impossible)
  · have pushed (a : Val) (link : (encodeSizeMeasurePlace place).callerLink.Contains a) :
        a ∈ traceWrites head := by
      have bottom : before.regs.get .rsp - 32 = place.stack.base := by
        rw [encode_size_stack_pointer entry, BitVec.add_sub_cancel]
      rw [prefix_write_words]
      exact List.mem_append_right _ (word_from_region (base := before.regs.get .rsp - 32) (by rwa [bottom]))
    have upgraded : TraceInitialized
        (entryReadable (.encodeSize items data scratch output itemOffset dataOffset records bytes) place)
        (fun a => False ∨ a ∈ traceWrites head) inner := by
      -- Promote the inner link grant into an already-written byte at entry.
      have changeInitial {events : List Event} {written : Val → Prop}
          (checks : TraceInitialized
            (entryReadable (.measure items data scratch itemOffset dataOffset records bytes)
              (encodeSizeMeasurePlace place)) written events) :
          TraceInitialized
            (entryReadable (.encodeSize items data scratch output itemOffset dataOffset records bytes) place)
            (fun a => written a ∨ a ∈ traceWrites head) events := by
        induction events generalizing written with
        | nil => trivial
        | cons event tail ih =>
          refine ⟨?_, (ih checks.2).mono ?_⟩
          · intro a accesses
            rcases checks.1 a accesses with (input | header | link) | earlier
            · exact .inl (.inl input)
            · exact .inl (.inr (.inl header))
            · exact .inr (.inr (pushed a link))
            · exact .inr (.inl earlier)
          · intro a prior
            rcases prior with (earlier | there) | inHead
            · exact .inl (.inl earlier)
            · exact .inr there
            · exact .inl (.inr inHead)
      exact changeInitial inv
    apply traceInitialized_attach upgraded
    apply traceInitialized_of_reads
    intro a reads
    rcases suffix a reads with init | inHead | inInner
    · exact .inl init
    · exact .inr (.inl (.inr inHead))
    · exact .inr (.inr inInner)

theorem encode_size_failure_reads_ready
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encodeSize call place authority before) :
    ∀ a ∈ traceReads (encodeSizeStatusTrace place.code.base (before.regs.get .rsp - 24) ++
        encodeSizeReturnTrace place.code.base (before.regs.get .rsp - 24)),
      entryReadable call place a ∨ a ∈ traceWrites
        (encodeSizePrologueTrace place.code.base (before.regs.get .rsp)) := by
  rw [failure_reads]
  exact wrapper_return_ready entry

theorem encode_size_success_reads_ready
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    {middle : List Event} {scratch output : Val} {root : Nat}
    (entry : Entry target .encodeSize call place authority before)
    (rootReady : ∀ a ∈ initializedWord (scratch + 8), a ∈ traceWrites middle) :
    ∀ a ∈ traceReads (encodeSizeSuccessTrace place.code.base (before.regs.get .rsp - 24) scratch output root),
      entryReadable call place a ∨ a ∈ traceWrites
        (encodeSizePrologueTrace place.code.base (before.regs.get .rsp)) ∨ a ∈ traceWrites middle := by
  rw [success_reads]
  intro a reads
  rcases List.mem_append.mp reads with rootWord | restored
  · exact .inr (.inr (rootReady a rootWord))
  · exact (wrapper_return_ready entry a restored).imp_right Or.inl

end Rlp.X86_64
