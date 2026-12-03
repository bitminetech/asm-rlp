import RlpProofs.X86_64.EncodePublicTrace

namespace Rlp.X86_64

open X86

def TraceRanges (read write : Val → Prop) (events : List Event) : Prop :=
  (∀ a ∈ traceReads events, read a) ∧ (∀ a ∈ traceWrites events, write a)

theorem TraceRanges.append {read write : Val → Prop} {head tail : List Event}
    (a : TraceRanges read write head) (b : TraceRanges read write tail) :
    TraceRanges read write (head++tail) := by
  constructor
  · intro addr h
    rw [traceReads_append] at h
    exact (List.mem_append.mp h).elim (a.1 addr) (b.1 addr)
  · intro addr h
    rw [traceWrites_append] at h
    exact (List.mem_append.mp h).elim (a.2 addr) (b.2 addr)

theorem TraceRanges.weaken {r w r' w' : Val → Prop} {events : List Event}
    (h : TraceRanges r w events) (a : ∀ x, r x → r' x) (b : ∀ x, w x → w' x) :
    TraceRanges r' w' events := ⟨fun x hx => a x (h.1 x hx), fun x hx => b x (h.2 x hx)⟩

theorem TraceRanges.of_eq {r w : Val → Prop} {events : List Event}
    (reads : traceReads events = []) (writes : traceWrites events = []) : TraceRanges r w events := by
  simp [TraceRanges, reads, writes]

theorem traceReads_stackEvent (sp : Val) (events : List Event) :
    traceReads (events.map (stackEvent sp)) = traceReads events := by
  induction events with
  | nil => rfl
  | cons e tail ih =>
    change e.public.reads ++ traceReads (tail.map (stackEvent sp)) = e.public.reads ++ traceReads tail
    rw [ih]

theorem traceWrites_stackEvent (sp : Val) (events : List Event) :
    traceWrites (events.map (stackEvent sp)) = traceWrites events := by
  induction events with
  | nil => rfl
  | cons e tail ih =>
    change e.public.writes ++ traceWrites (tail.map (stackEvent sp)) = e.public.writes ++ traceWrites tail
    rw [ih]

theorem TraceRanges.stackEvent {r w : Val → Prop} {events : List Event}
    (scope : TraceRanges r w events) (sp : Val) : TraceRanges r w (events.map (stackEvent sp)) := by
  simpa only [TraceRanges, traceReads_stackEvent, traceWrites_stackEvent] using scope

theorem lanes_of_addresses {kind : AccessKind} {base a : Val} {width : Nat}
    (member : a ∈ (Access.mk kind base width).addresses) :
    ∃ i < width, a = base + BitVec.ofNat 64 i := by
  obtain ⟨i, inside, eq⟩ := List.mem_map.mp member
  exact ⟨i, List.mem_range.mp inside, eq.symm⟩

theorem copy_shape_write_range {base src dst a : Val} {remaining : Nat}
    (member : a ∈ traceWrites (copyRunShape base src dst remaining)) :
    ∃ i < remaining, a = dst + BitVec.ofNat 64 i := by
  have byteTail {src dst : Val} {n : Nat} (read : a ∈ traceWrites (copyTailShape base src dst n)) :
      ∃ i < n, a = dst + BitVec.ofNat 64 i := by
    induction n generalizing src dst with
    | zero => simp [copyTailShape, byteCopyGate, traceWrites, traceMark, Event.public] at read
    | succ n ih =>
      rw [copyTailShape, traceWrites_append] at read
      rcases List.mem_append.mp read with now | later
      · have atZero : a = dst := by
          simpa [byteCopyShape, byteCopyGate, traceWrites, traceMark, Event.public, Access.addresses] using now
        exact ⟨0, by omega, by simpa using atZero⟩
      · obtain ⟨i, hi, eq⟩ := ih later
        exact ⟨1+i, by omega, by rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩
  induction remaining using Nat.strongRecOn generalizing src dst with
  | ind n ih =>
    rw [copyRunShape] at member
    split at member
    · rw [traceWrites_append] at member
      rcases List.mem_append.mp member with now | later
      · simp [wordCopyGate, traceWrites, traceMark, Event.public] at now
      · exact byteTail later
    · rename_i enough
      rw [traceWrites_append] at member
      rcases List.mem_append.mp member with now | later
      · have lanes : a ∈ (Access.mk .write dst 8).addresses := by
          simpa [wordCopyShape, wordCopyGate, traceWrites, traceMark, Event.public] using now
        obtain ⟨i, inside, eq⟩ := lanes_of_addresses lanes
        exact ⟨i, by omega, eq⟩
      · obtain ⟨i, hi, eq⟩ := ih (n-8) (by omega) later
        exact ⟨8+i, by omega, by rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩

theorem header_digits_ranges (route : HeaderDigitRoute) (base dest value : Val) (n : Nat) :
    TraceRanges (fun _ => False) (copiedRange dest n) (headerDigitsShape route base dest value n) := by
  induction n generalizing dest with
  | zero => simp [TraceRanges, headerDigitsShape, traceReads, traceWrites]
  | succ n ih =>
    rw [headerDigitsShape]
    apply TraceRanges.append
    · constructor
      · simp [headerDigitShape, traceReads, traceMark, Event.public]
      · intro a h
        have eq : a = dest := by
          simpa [headerDigitShape, traceWrites, traceMark, Event.public, Access.addresses] using h
        exact ⟨0, by omega, by simpa using eq⟩
    · exact (ih (dest:=dest+1)).weaken (fun _ h => h) (fun a ⟨i, hi, eq⟩ =>
        ⟨1+i, by omega, by rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩)

theorem long_prefix_ranges (route : HeaderDigitRoute) (base dest : Val) (n : Nat) :
    TraceRanges (fun _ => False) (copiedRange dest (1+EthLib.Base.ByteOrder.byteLength n))
      (longPrefixShape route base dest n) := by
  rw [longPrefixShape]
  apply TraceRanges.append
  · constructor
    · simp [longLeadShape, byteEmitShape, traceReads, traceMark, Event.public]
    · intro a h
      have eq : a = dest := by
        simpa [longLeadShape, byteEmitShape, traceWrites, traceMark, Event.public, Access.addresses] using h
      exact ⟨0, by omega, by simpa using eq⟩
  · exact (header_digits_ranges route base (dest+1) _ _).weaken (fun _ h => h) (fun a ⟨i, hi, eq⟩ =>
      ⟨1+i, by omega, by rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl⟩)

theorem short_prefix_ranges (route : ShortPrefixRoute) (base dest : Val) :
    TraceRanges (fun _ => False) (copiedRange dest 1) (shortPrefixShape route base dest) := by
  constructor
  · simp [shortPrefixShape, byteEmitShape, traceReads, traceMark, Event.public]
  · intro a h
    have eq : a = dest := by
      simpa [shortPrefixShape, byteEmitShape, traceWrites, traceMark, Event.public, Access.addresses] using h
    exact ⟨0, by decide, by simpa using eq⟩

end Rlp.X86_64
