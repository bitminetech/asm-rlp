import RlpProofs.X86_64.EncodeBodySafety
import RlpProofs.X86_64.EncodeMeasureHistory
import RlpProofs.X86_64.EncodeSafeReplay
import RlpProofs.ReadableFootprint

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Reference Rlp.Layout

private theorem initialized_rebase {l r p q : Val → Prop} {events : List Event}
    (h : TraceInitialized l p events)
    (before : ∀ a, l a ∨ p a → r a ∨ q a) : TraceInitialized r q events := by
  induction events generalizing p q with
  | nil => trivial
  | cons e tail ih =>
    refine ⟨fun a read => before a (h.1 a read), ih h.2 ?_⟩
    intro a possible
    rcases possible with orig | old | atE
    · exact (before a (.inl orig)).imp_right Or.inl
    · exact (before a (.inr old)).imp_right Or.inl
    · exact .inr (.inr atE)

private theorem initialized_append {init writes : Val → Prop} {prefixTrace tail : List Event}
    (a : TraceInitialized init writes prefixTrace)
    (b : TraceInitialized init (fun x => writes x ∨ x ∈ traceWrites prefixTrace) tail) :
    TraceInitialized init writes (prefixTrace++tail) := by
  induction prefixTrace generalizing writes with
  | nil => exact b.mono fun _ h => h.resolve_right List.not_mem_nil
  | cons first later ih =>
    refine ⟨a.1, ih a.2 (b.mono ?_)⟩
    intro x old
    rcases old with old | fresh
    · exact .inl (.inl old)
    · rcases List.mem_append.mp fresh with atFirst | after
      · exact .inl (.inr atFirst)
      · exact .inr after

private theorem initialized_region_word {base a : Val} (known : (Region.mk base 8).Contains a) :
    a ∈ initializedWord base := by
  obtain ⟨start, last⟩ := known
  change base.toNat ≤ a.toNat at start
  change a.toNat < base.toNat+8 at last
  apply List.mem_map.mpr
  have lane : a.toNat-base.toNat < 8 := by omega
  refine ⟨a.toNat-base.toNat, List.mem_range.mpr lane, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat-base.toNat < 2^64),
    Nat.add_sub_of_le start, Nat.mod_eq_of_lt a.isLt]

theorem encode_prologue_writes (base sp : Val) :
    traceWrites (encodeSaveTrace base sp ++ encodeSetupTrace base sp) =
      initializedWord (sp-8) ++ initializedWord (sp-16) ++ initializedWord (sp-24) ++
      initializedWord (sp-32) ++ initializedWord (sp-40) ++ initializedWord (sp-48) ++ initializedWord (sp-64) := by
  simp [traceWrites, traceMark, Event.public, stackEvent, initializedWord, encodeSaveTrace, encodeSetupTrace,
    List.append_assoc, Access.addresses]

private theorem encode_restore_reads (base sp : Val) :
    traceReads (encodeRestoreTrace base (sp-56)) =
      initializedWord (sp-48) ++ initializedWord (sp-40) ++ initializedWord (sp-32) ++
      initializedWord (sp-24) ++ initializedWord (sp-16) ++ initializedWord (sp-8) ++ initializedWord sp := by
  change initializedWord (sp-56+8) ++ (initializedWord (sp-56+16) ++
    (initializedWord (sp-56+24) ++ (initializedWord (sp-56+32) ++
    (initializedWord (sp-56+40) ++ (initializedWord (sp-56+48) ++ initializedWord (sp-56+56)))))) = _
  have sh (d e : Val) (eq : -(56 : Val)+d = -e) : sp-56+d = sp-e := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, eq, ← BitVec.sub_eq_add_neg]
  have zero : sp - (0 : Val) = sp := BitVec.sub_zero sp
  rw [sh 8 48 (by decide), sh 16 40 (by decide), sh 24 32 (by decide),
    sh 32 24 (by decide), sh 40 16 (by decide), sh 48 8 (by decide), sh 56 0 (by decide),
    zero]
  simp only [List.append_assoc]

theorem encode_linked_initialized
    {items data scratch output : Region} {iOff dOff : Nat} {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before)
    (innerInit : TraceInitialized (entryReadable (.measure items data scratch iOff dOff records bytes)
      (encodeMeasurePlace place)) (fun _ => False)
      ((measureCallShape place.code.base items.base data.base scratch.base place.stack.base
          iOff dOff scratch.bytes records bytes).map (stackEvent place.stack.base))) :
    TraceInitialized (entryReadable (.encode items data scratch output iOff dOff records bytes) place)
      (fun _ => False)
      (encodeLinkedTrace place.code place.stack output items.base data.base scratch.base iOff dOff
        scratch.bytes records bytes) := by
  let call := Call.encode items data scratch output iOff dOff records bytes
  let base := place.code.base
  let sp := place.stack.base+64
  let pre := encodeSaveTrace base sp ++ encodeSetupTrace base sp
  let inner := (measureCallShape base items.base data.base scratch.base place.stack.base
    iOff dOff scratch.bytes records bytes).map (stackEvent place.stack.base)
  let body := (encodeBodyShape place.code output items.base data.base scratch.base iOff dOff scratch.bytes
    records bytes).map (stackEvent (sp-56))
  let restore := encodeRestoreTrace base (sp-56)
  have beforeSP := encode_stack_pointer entry
  have preReads : traceReads pre = [] := rfl
  have nested : TraceInitialized (entryReadable call place) (fun a => a ∈ traceWrites pre) inner := by
    apply initialized_rebase innerInit
    intro a h
    rcases h with (input | header | link) | impossible
    · exact .inl (.inl input)
    · exact .inl (.inr (.inl (.inl header)))
    · refine .inr ?_
      have w := initialized_region_word (show (Region.mk place.stack.base 8).Contains a from link)
      have bottom : sp-64 = place.stack.base := by dsimp [sp]; rw [BitVec.add_sub_cancel]
      dsimp only [pre]
      rw [encode_prologue_writes, bottom]
      exact List.mem_append_right _ w
    · contradiction
  have readyRestore : ∀ a ∈ traceReads restore, entryReadable call place a ∨ a ∈ traceWrites pre := by
    intro a reads
    change a ∈ traceReads (encodeRestoreTrace base (sp-56)) at reads
    rw [encode_restore_reads] at reads
    have merged : a ∈ traceWrites pre ∨ a ∈ initializedWord sp := by
      dsimp only [pre]
      rw [encode_prologue_writes]
      simp only [List.mem_append, or_assoc] at reads ⊢
      rcases reads with h | h | h | h | h | h | h
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

    rcases merged with saved | link
    · exact .inr saved
    · apply Or.inl
      apply Or.inr
      apply Or.inr
      have rhs : place.callerLink.base = sp := entry.2.2.2.2.linkBase.trans beforeSP
      obtain ⟨j, hj, rfl⟩ := lanes_of_addresses link
      rw [← rhs]
      exact code_address entry.2.2.1.2.2.1 (entry.2.2.2.2.linkSize.symm ▸ hj)
  have bodyScope := (encode_body_ranges place.code entry.2.1).stackEvent (sp-56)
  have bodyInitialized : ∀ a ∈ traceReads body,
      entryReadable call place a ∨ a ∈ traceWrites pre ∨ a ∈ traceWrites inner := by
    intro a lane
    rcases bodyScope.1 a lane with (input | header) | ⟨sizes, success, slot⟩
    · exact .inl (.inl input)
    · exact .inl (.inr (.inl header))
    · apply Or.inr
      apply Or.inr
      obtain ⟨i, _, inside, j, hj, rfl⟩ := slot
      dsimp [inner]
      rw [traceWrites_stackEvent]
      apply encode_measured_slots_written base items.base data.base scratch.base place.stack.base
        iOff dOff scratch.bytes entry.2.1.1.2.2.1 success inside
      apply List.mem_map.mpr
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have finished : TraceInitialized (entryReadable call place)
      (fun a => a ∈ traceWrites pre ∨ a ∈ traceWrites inner) (body++restore) := by
    apply TraceInitialized.prepend_ready bodyInitialized
    apply traceInitialized_of_reads
    intro a h
    exact (readyRestore a h).imp_right Or.inl
  have together := initialized_append nested finished
  have result : TraceInitialized (entryReadable call place) (fun _ => False) (pre++(inner++(body++restore))) := by
    apply TraceInitialized.prepend
    · simp [preReads]
    · exact together.mono (fun _ h => .inr h)
  change TraceInitialized (entryReadable call place) (fun _ => False) _
  unfold encodeLinkedTrace
  dsimp only
  rw [encode_suffix_shape]
  simpa only [pre, inner, body, restore, base, sp, List.append_assoc] using result

end Rlp.X86_64
