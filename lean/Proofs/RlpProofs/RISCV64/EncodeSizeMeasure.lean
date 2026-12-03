import RlpProofs.RISCV64.MeasureNested
import RlpProofs.RISCV64.NestedReplay

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement Event)
open Rlp.Reference Rlp.Layout

theorem measure_footprint_to_size {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {addr : Addr}
    (h : p.footprint (.measure items data scratch ioff doff rs payload) addr) :
    p.footprint (.encodeSize items data scratch out ioff doff rs payload) addr := by
  obtain ⟨region, member, inside⟩ := h
  exact ⟨region, by
    simp only [Call.inputs, Call.mutableRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member ⊢
    rcases member with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), inside⟩

theorem measure_authorized_to_size {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {rows : List (CPU × Op)}
    (authorized : AuthorizedRows (.measure items data scratch ioff doff rs payload) p rows) :
    AuthorizedRows (.encodeSize items data scratch out ioff doff rs payload) p rows := by
  intro row observed operand requested
  have h := authorized row observed operand requested
  cases operand with
  | fetch => exact True.intro
  | read addr width =>
    refine ⟨h.1, fun lane inside => ⟨measure_footprint_to_size (h.2 lane inside).1, ?_⟩⟩
    rcases (h.2 lane inside).2 with args | header | stack | ⟨r, member, covered⟩
    · exact Or.inl args
    · exact Or.inr (Or.inl header)
    · exact Or.inr (Or.inr (Or.inl stack))
    · exact Or.inr (Or.inr (Or.inr ⟨r, by simpa only [Call.mutableRegions, List.mem_cons] using
        (Or.inl (List.mem_singleton.mp member) : r = scratch ∨ r ∈ [out]), covered⟩))
  | write addr width =>
    refine ⟨h.1, fun lane inside => ?_⟩
    rcases h.2 lane inside with stack | ⟨r, member, covered⟩
    · exact Or.inl stack
    · exact Or.inr ⟨r, by simpa only [Call.mutableRegions, List.mem_cons] using
        (Or.inl (List.mem_singleton.mp member) : r = scratch ∨ r ∈ [out]), covered⟩

theorem measure_history_to_size {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {events : List Event}
    {before after : List Addr} (inclusion : before ⊆ after)
    (history : ReadsAfterWrites (.measure items data scratch ioff doff rs payload) p before events) :
    ReadsAfterWrites (.encodeSize items data scratch out ioff doff rs payload) p after events := by
  induction events generalizing before after with
  | nil => exact True.intro
  | cons current later ih =>
    refine ⟨?_, ih (by
      intro a before
      rcases List.mem_append.mp before with new | old
      · exact List.mem_append_left _ new
      · exact List.mem_append_right _ (inclusion old)) history.2⟩
    intro addr observed
    rcases history.1 addr observed with arg | header | link | write
    · exact Or.inl arg
    · exact Or.inr (Or.inl header)
    · exact Or.inr (Or.inr (Or.inl link))
    · exact Or.inr (Or.inr (Or.inr (inclusion write)))

#print axioms measure_authorized_to_size
#print axioms measure_history_to_size

end Rlp.RISCV64
