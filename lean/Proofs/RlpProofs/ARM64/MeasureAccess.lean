import RlpProofs.ARM64.MeasurePath

namespace Rlp.ARM64

open Rlp.Baseline (Event)

/-- Bounds on each read or write byte of a recorded machine fragment. -/
def ReadsFrom (trace : List Event) (allowed : Addr → Prop) : Prop :=
  ∀ e ∈ trace, ∀ addr ∈ e.reads, allowed addr

def WritesTo (trace : List Event) (allowed : Addr → Prop) : Prop :=
  ∀ e ∈ trace, ∀ addr ∈ e.writes, allowed addr

theorem ReadsFrom.append {first last : List Event} {allowed : Addr → Prop}
    (head : ReadsFrom first allowed) (tail : ReadsFrom last allowed) :
    ReadsFrom (first ++ last) allowed := by
  intro e member a read
  exact (List.mem_append.mp member).elim (fun h => head e h a read) (fun h => tail e h a read)

theorem ReadsFrom.mono {trace : List Event} {first last : Addr → Prop}
    (reads : ReadsFrom trace first) (subset : ∀ addr, first addr → last addr) :
    ReadsFrom trace last :=
  fun e member addr read => subset addr (reads e member addr read)

theorem ReadsFrom.of_flatMap {trace : List Event} {allowed : Addr → Prop} {addresses : List Addr}
    (reads : trace.flatMap (·.reads) = addresses)
    (granted : ∀ addr ∈ addresses, allowed addr) : ReadsFrom trace allowed := by
  intro e member addr read
  apply granted
  rw [← reads]
  exact List.mem_flatMap.mpr ⟨e, member, read⟩

theorem ReadsFrom.no_reads {trace : List Event} {allowed : Addr → Prop}
    (readonly : ∀ e ∈ trace, e.reads = []) : ReadsFrom trace allowed :=
  .of_flatMap (List.flatMap_eq_nil_iff.mpr readonly) (by simp)

theorem WritesTo.of_flatMap {trace : List Event} {allowed : Addr → Prop} {addresses : List Addr}
    (writes : trace.flatMap (·.writes) = addresses)
    (granted : ∀ addr ∈ addresses, allowed addr) : WritesTo trace allowed := by
  intro e member addr write
  apply granted
  rw [← writes]
  exact List.mem_flatMap.mpr ⟨e, member, write⟩

theorem writes_append {first tail : List Event} {allowed : Addr → Prop}
    (prefixes : WritesTo first allowed) (suffixes : WritesTo tail allowed) :
    WritesTo (first ++ tail) allowed := by
  intro e member a read
  exact (List.mem_append.mp member).elim (fun h => prefixes e h a read) (fun h => suffixes e h a read)

theorem measure_range_member {base : Addr} {offset width : Nat} {a : Addr}
    (member : a ∈ measureByteRange (base + BitVec.ofNat 64 offset) width) :
    ∃ lane, lane < width ∧ a = base + BitVec.ofNat 64 (offset + lane) := by
  obtain ⟨lane, h, rfl⟩ := List.mem_map.mp member
  exact ⟨lane, List.mem_range.mp h, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

def AccessTrace (input writable : Addr → Prop) (written : List Addr) : List Event → Prop
  | [] => True
  | e :: rest =>
    (∀ a ∈ e.reads, input a ∨ a ∈ written) ∧
    (∀ a ∈ e.writes, writable a) ∧ AccessTrace input writable (e.writes ++ written) rest

theorem AccessTrace.prior_mono {input writable : Addr → Prop} {written extra : List Addr}
    {events : List Event} (trace : AccessTrace input writable written events)
    (prior : ∀ addr ∈ written, addr ∈ extra) :
    AccessTrace input writable extra events := by
  induction events generalizing written extra with
  | nil => trivial
  | cons e tail ih =>
    obtain ⟨reads, writes, rest⟩ := trace
    refine ⟨(fun a h => (reads a h).imp id (prior a)), writes, ih rest ?_⟩
    intro a h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp id (prior a))

theorem AccessTrace.of_bounds {input writable : Addr → Prop} {written : List Addr}
    {events : List Event} (reads : ReadsFrom events (fun a => input a ∨ a ∈ written))
    (writes : WritesTo events writable) :
    AccessTrace input writable written events := by
  induction events with
  | nil => trivial
  | cons e tail ih =>
    refine ⟨reads e List.mem_cons_self, writes e List.mem_cons_self, ?_⟩
    exact (ih (fun event h => reads event (List.mem_cons_of_mem _ h))
      (fun event h => writes event (List.mem_cons_of_mem _ h))).prior_mono
      (fun _ h => List.mem_append.mpr (Or.inr h))

theorem AccessTrace.append {input writable : Addr → Prop} {written : List Addr}
    {head tail : List Event} (first : AccessTrace input writable written head)
    (last : AccessTrace input writable (head.flatMap (·.writes) ++ written) tail) :
    AccessTrace input writable written (head ++ tail) := by
  induction head generalizing written with
  | nil => exact last
  | cons e rest ih =>
    refine ⟨first.1, first.2.1, ih first.2.2 ?_⟩
    apply last.prior_mono
    intro a h
    simpa only [List.flatMap_cons, List.mem_append, or_assoc, or_left_comm] using h

theorem AccessTrace.mono {read write moreRead moreWrite : Addr → Prop} {prior : List Addr}
    {events : List Event} (trace : AccessTrace read write prior events)
    (readable : ∀ a, read a → moreRead a) (writable : ∀ a, write a → moreWrite a) :
    AccessTrace moreRead moreWrite prior events := by
  induction events generalizing prior with
  | nil => trivial
  | cons e rest ih =>
    exact ⟨(fun a h => (trace.1 a h).imp (readable a) id),
      (fun a h => writable a (trace.2.1 a h)), ih trace.2.2⟩

theorem AccessTrace.writes {read write : Addr → Prop} {prior : List Addr} {events : List Event}
    (trace : AccessTrace read write prior events) : WritesTo events write := by
  induction events generalizing prior with
  | nil => simp [WritesTo]
  | cons e tail ih =>
    intro event member a h
    rcases List.mem_cons.mp member with rfl | later
    · exact trace.2.1 a h
    · exact (ih trace.2.2) event later a h

end Rlp.ARM64
