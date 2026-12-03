import RlpProofs.RISCV64.ObservationSafety

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (fetchFootprint)
open Crypto.Baseline (Authority)
open Rlp.Baseline (Placement Event SafeTrace StackAccess)
open Rlp.Layout

private theorem addressSpan_mem {a q : Addr} {n : Nat} (h : q ∈ addressSpan a n) :
    ∃ j < n, q = a + BitVec.ofNat 64 j := by
  obtain ⟨j, below, exactAddr⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp below, exactAddr.symm⟩

private theorem fetchFootprint_pos (s : CPU) : 0 < fetchFootprint s.mem s.pc := by
  unfold fetchFootprint
  split <;> decide

private theorem fetchFootprint_small (s : CPU) : fetchFootprint s.mem s.pc ≤ 4 := by
  unfold fetchFootprint
  split <;> decide

/-- Observational safety for linked rows that may cross a routine boundary.
The same caller supplies permission authority throughout the whole call. -/
theorem safe_linked_observations {c : Call} {p : Placement} {auth : Authority}
    {rows : List (CPU × Op)} {written : List Addr}
    (valid : p.valid c auth) (access : AuthorizedRows c p rows)
    (code : ∀ row ∈ rows, ∀ j < 4, p.code.Contains (row.1.pc + BitVec.ofNat 64 j))
    (stack : ∀ event rest, (rows.map fun row => observation row.2 row.1) = event :: rest ∨
        (∃ prev, rows.map (fun row => observation row.2 row.1) = prev ++ event :: rest) →
        StackAccess p.stack event rest)
    (temporal : ReadsAfterWrites c p written (rows.map fun row => observation row.2 row.1)) :
    SafeTrace c p auth written (rows.map fun row => observation row.2 row.1) := by
  have readGrant := valid.2.2.2.2.2.2.2.1
  have writeGrant := valid.2.2.2.2.2.2.2.2
  have codeGrant := valid.2.2.2.2.2.2.1
  induction rows generalizing written with
  | nil => exact True.intro
  | cons row rows ih =>
    obtain ⟨before, op⟩ := row
    refine ⟨?_, ?_, ?_, ?_, stack _ _ (Or.inl rfl), ?_⟩
    · change before.pc ∈ addressSpan before.pc (fetchFootprint before.mem before.pc)
      apply List.mem_map.mpr
      exact ⟨0, List.mem_range.mpr (fetchFootprint_pos before), by simp⟩
    · intro a seen
      obtain ⟨j, small, rfl⟩ := addressSpan_mem seen
      have held := code (before,op) List.mem_cons_self j
        (Nat.lt_of_lt_of_le small (fetchFootprint_small before))
      exact ⟨held, codeGrant _ held⟩
    · intro a seen
      have now := temporal.1 a seen
      obtain ⟨operand, member, lane⟩ := List.mem_flatMap.mp seen
      cases operand with
      | fetch => simp at lane
      | write => simp at lane
      | read addr width =>
        obtain ⟨j, small, rfl⟩ := addressSpan_mem lane
        have scope := (access (before,op) List.mem_cons_self _ member).2 j small
        refine ⟨?_, now⟩
        rcases scope.2 with arg | header | inStack | inMutable
        · exact readGrant _ (Or.inl arg)
        · exact readGrant _ (Or.inr (Or.inl header))
        · exact readGrant _ (Or.inr (Or.inr inStack))
        · exact (writeGrant _ (Or.inr inMutable)).1
    · intro a seen
      obtain ⟨operand, member, lane⟩ := List.mem_flatMap.mp seen
      cases operand with
      | fetch => simp at lane
      | read => simp at lane
      | write addr width =>
        obtain ⟨j, small, rfl⟩ := addressSpan_mem lane
        have whereAt := (access (before,op) List.mem_cons_self _ member).2 j small
        exact ⟨(writeGrant _ whereAt).2, whereAt⟩
    · exact ih (fun row mem => access row (List.mem_cons_of_mem _ mem))
        (fun row mem => code row (List.mem_cons_of_mem _ mem))
        (fun e rest suffix => stack e rest (Or.inr (by
          rcases suffix with exactTail | ⟨prev, appendTail⟩
          · exact ⟨[observation op before], congrArg (observation op before :: ·) exactTail⟩
          · exact ⟨observation op before :: prev, congrArg (observation op before :: ·) appendTail⟩)))
        temporal.2

/-- If every read is already initialized on entry to a fragment, appending
its writes preserves eligibility for subsequent instructions. -/
theorem ReadsAfterWrites.of_existing {c : Call} {p : Placement} {events : List Event}
    {written : List Addr} (old : ∀ e ∈ events, ∀ a ∈ e.reads,
      c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ a ∈ written) :
    ReadsAfterWrites c p written events := by
  induction events generalizing written with
  | nil => exact True.intro
  | cons e rest ih =>
    refine ⟨old e List.mem_cons_self, ih ?_⟩
    intro f seen a read
    rcases old f (List.mem_cons_of_mem _ seen) a read with input | header | link | committed
    · exact Or.inl input
    · exact Or.inr (Or.inl header)
    · exact Or.inr (Or.inr (Or.inl link))
    · exact Or.inr (Or.inr (Or.inr (List.mem_append_right _ committed)))

theorem ReadsAfterWrites.weaken_initial {c : Call} {p : Placement} {events : List Event}
    {small large : List Addr} (history : ReadsAfterWrites c p small events)
    (contains : ∀ a ∈ small, a ∈ large) : ReadsAfterWrites c p large events := by
  induction events generalizing small large with
  | nil => exact True.intro
  | cons e events ih =>
    refine ⟨?_, ih history.2 ?_⟩
    · intro a inReads
      rcases history.1 a inReads with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (contains a h)))
    · intro a seen
      rcases List.mem_append.mp seen with newer | old
      · exact List.mem_append_left _ newer
      · exact List.mem_append_right _ (contains a old)

theorem written_history_member {events : List Event} {initial : List Addr} {byte : Addr} :
    byte ∈ events.foldl (fun before e => e.writes ++ before) initial ↔
      byte ∈ initial ∨ ∃ e ∈ events, byte ∈ e.writes := by
  induction events generalizing initial with
  | nil => simp
  | cons e events ih =>
    simp only [List.foldl_cons, ih, List.mem_append, List.mem_cons]
    constructor
    · rintro ((now | previous) | ⟨event, seen, changed⟩)
      · exact Or.inr ⟨e, Or.inl rfl, now⟩
      · exact Or.inl previous
      · exact Or.inr ⟨event, Or.inr seen, changed⟩
    · rintro (previous | ⟨event, seen, changed⟩)
      · exact Or.inl (Or.inr previous)
      · rcases seen with rfl | later
        · exact Or.inl (Or.inl changed)
        · exact Or.inr ⟨event, later, changed⟩

#print axioms safe_linked_observations

end Rlp.RISCV64
