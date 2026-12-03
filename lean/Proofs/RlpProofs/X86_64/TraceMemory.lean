import RlpProofs.X86_64.Native

namespace Rlp.X86_64

open X86

def traceReads (events : List Event) : List Val :=
  events.flatMap (fun event => event.public.reads)

def traceWrites (events : List Event) : List Val :=
  events.flatMap (fun event => event.public.writes)

theorem traceReads_append (first tail : List Event) :
    traceReads (first ++ tail) = traceReads first ++ traceReads tail := by
  simp only [traceReads, List.flatMap_append]

theorem traceWrites_append (first tail : List Event) :
    traceWrites (first ++ tail) = traceWrites first ++ traceWrites tail := by
  simp only [traceWrites, List.flatMap_append]

/-- The read/write discipline is ordered by retirement. Each load may use an
entry-readable byte or a byte initialized by an earlier native store. -/
def TraceInitialized (initial written : Val → Prop) : List Event → Prop
  | [] => True
  | event :: tail =>
    (∀ a ∈ event.public.reads, initial a ∨ written a) ∧
    TraceInitialized initial (fun a => written a ∨ a ∈ event.public.writes) tail

theorem TraceInitialized.mono {initial before after : Val → Prop} {trace : List Event}
    (proof : TraceInitialized initial before trace) (later : ∀ a, before a → after a) :
    TraceInitialized initial after trace := by
  induction trace generalizing before after with
  | nil => trivial
  | cons event tail ih =>
    exact ⟨fun a member => (proof.1 a member).imp_right (later a),
      ih proof.2 (fun a => Or.imp_left (later a))⟩

theorem TraceInitialized.prepend {initial written : Val → Prop} {head tail : List Event}
    (starts : ∀ a ∈ traceReads head, initial a ∨ written a)
    (ends : TraceInitialized initial (fun a => written a ∨ a ∈ traceWrites head) tail) :
    TraceInitialized initial written (head ++ tail) := by
  induction head generalizing written with
  | nil =>
    exact ends.mono fun a atStart => atStart.resolve_right List.not_mem_nil
  | cons event rest ih =>
    refine ⟨fun a read => starts a (List.mem_append.mpr (.inl read)), ih ?_ ?_⟩
    · intro a read
      exact (starts a (List.mem_append.mpr (.inr read))).imp_right Or.inl
    · refine ends.mono fun a previous => ?_
      rcases previous with existing | earlier
      · exact .inl (.inl existing)
      · rcases List.mem_append.mp earlier with thisEvent | other
        · exact .inl (.inr thisEvent)
        · exact .inr other

theorem traceInitialized_of_reads {initial written : Val → Prop} {trace : List Event}
    (reads : ∀ a ∈ traceReads trace, initial a ∨ written a) :
    TraceInitialized initial written trace := by
  simpa only [List.append_nil] using TraceInitialized.prepend (tail := []) reads trivial

theorem TraceInitialized.prepend_empty {initial written : Val → Prop} {head tail : List Event}
    (reads : traceReads head = []) (later : TraceInitialized initial written tail) :
    TraceInitialized initial written (head ++ tail) := by
  apply TraceInitialized.prepend
  · rw [reads]
    simp
  · exact later.mono fun _ => Or.inl

theorem TraceInitialized.prepend_ready {initial written : Val → Prop} {head tail : List Event}
    (reads : ∀ a ∈ traceReads head, initial a ∨ written a)
    (later : TraceInitialized initial written tail) :
    TraceInitialized initial written (head ++ tail) :=
  TraceInitialized.prepend reads (later.mono fun _ => Or.inl)

theorem traceReads_append_subset {first tail : List Event} {cover : List Val}
    (left : ∀ a ∈ traceReads first, a ∈ cover) (right : ∀ a ∈ traceReads tail, a ∈ cover) :
    ∀ a ∈ traceReads (first ++ tail), a ∈ cover := by
  rw [traceReads_append]
  intro a membership
  rcases List.mem_append.mp membership with starts | ends
  · exact left a starts
  · exact right a ends

theorem TraceInitialized.mono_initial {initial other written : Val → Prop} {trace : List Event}
    (proof : TraceInitialized initial written trace) (inclusion : ∀ a, initial a → other a) :
    TraceInitialized other written trace := by
  induction trace generalizing written with
  | nil => trivial
  | cons event tail ih =>
    exact ⟨fun a member => (proof.1 a member).imp_left (inclusion a), ih proof.2⟩

end Rlp.X86_64
