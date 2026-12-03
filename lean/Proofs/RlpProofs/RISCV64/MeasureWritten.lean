import RlpProofs.RISCV64.ObservationSafety
import RlpProofs.RISCV64.MeasureMemory

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

/-- A lower bound on bytes already written by the measured invocation. -/
def WrittenSuffix (scratch : Addr) (n count : Nat) (written : List Addr) : Prop :=
  ∀ j, n ≤ j → j < count → ∀ lane, lane < 8 →
    cellAt scratch j + BitVec.ofNat 64 lane ∈ written

theorem WrittenSuffix.mono {scratch : Addr} {n count : Nat} {before after : List Addr}
    (suffix : WrittenSuffix scratch n count before) (preserved : before ⊆ after) :
    WrittenSuffix scratch n count after :=
  fun j lo hi lane small => preserved (suffix j lo hi lane small)

def accumulateWrites (old : List Addr) (e : Event) : List Addr := e.writes ++ old

theorem writesInto_mono (events : List Event) (written : List Addr) :
    written ⊆ events.foldl accumulateWrites written := by
  induction events generalizing written with
  | nil => exact List.Subset.refl _
  | cons event rest ih =>
    intro addr earlier
    exact ih (accumulateWrites written event) (List.mem_append_right _ earlier)

theorem writesInto_contains {events : List Event} {writer : Event} (seen : writer ∈ events)
    {addr : Addr} (touched : addr ∈ writer.writes) (written : List Addr) :
    addr ∈ events.foldl accumulateWrites written := by
  induction events generalizing written with
  | nil => simp at seen
  | cons head tail ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact writesInto_mono tail _ (List.mem_append_left _ touched)
    · exact ih later _

theorem WrittenSuffix.extend {events : List Event} {scratch : Addr} {n count : Nat}
    {written : List Addr} (suffix : WrittenSuffix scratch (n+1) count written)
    (writesSlot : ∀ lane < 8, ∃ e ∈ events, cellAt scratch n + BitVec.ofNat 64 lane ∈ e.writes) :
    WrittenSuffix scratch n count (events.foldl accumulateWrites written) := by
  intro j lo hi lane small
  by_cases same : j = n
  · subst j
    obtain ⟨e, seen, touched⟩ := writesSlot lane small
    exact writesInto_contains seen touched written
  · exact writesInto_mono events written (suffix j (by omega) hi lane small)

def EligibleRead (c : Call) (p : Placement) (extra : Addr → Prop) : Access → Prop
  | .read addr width => ∀ j < width.bytes, let a := addr + BitVec.ofNat 64 j
      c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ extra a
  | _ => True

def EligibleRows (c : Call) (p : Placement) (extra : Addr → Prop) (rows : List (CPU × Op)) : Prop :=
  ∀ row ∈ rows, ∀ a ∈ row.2.accesses row.1, EligibleRead c p extra a

theorem EligibleRows.read_history {c : Call} {p : Placement} {extra : Addr → Prop}
    {rows : List (CPU × Op)} {written : List Addr}
    (safe : EligibleRows c p extra rows) (initialized : ∀ addr, extra addr → addr ∈ written) :
    ReadsAfterWrites c p written (rows.map fun row => observation row.2 row.1) := by
  induction rows generalizing written with
  | nil => exact True.intro
  | cons row rows ih =>
    refine ⟨?_, ih (fun r mem => safe r (List.mem_cons_of_mem _ mem))
      (fun a extra => List.mem_append_right _ (initialized a extra))⟩
    intro addr seen
    obtain ⟨access, member, lane⟩ := List.mem_flatMap.mp seen
    cases access with
    | fetch => simp at lane
    | write => simp at lane
    | read base width =>
      obtain ⟨j, small, eq⟩ := List.mem_map.mp lane
      subst addr
      rcases safe row List.mem_cons_self _ member j (List.mem_range.mp small) with input | header | link | ready
      · exact Or.inl input
      · exact Or.inr (Or.inl header)
      · exact Or.inr (Or.inr (Or.inl link))
      · exact Or.inr (Or.inr (Or.inr (initialized _ ready)))

#print axioms WrittenSuffix.extend
#print axioms EligibleRows.read_history

end Rlp.RISCV64
