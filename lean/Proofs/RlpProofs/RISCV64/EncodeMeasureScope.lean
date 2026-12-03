import RlpProofs.RISCV64.MeasureNested

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement Event)
open Rlp.Reference Rlp.Layout

theorem measure_footprint_to_encode {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {addr : Addr}
    (h : p.footprint (.measure items data scratch ioff doff rs payload) addr) :
    p.footprint (.encode items data scratch out ioff doff rs payload) addr := by
  obtain ⟨region, member, inside⟩ := h
  refine ⟨region, ?_, inside⟩
  simp only [Call.inputs, Call.mutableRegions, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member ⊢
  tauto

theorem measure_access_to_encode {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {operand : Access}
    (h : AccessAuthorized (.measure items data scratch ioff doff rs payload) p operand) :
    AccessAuthorized (.encode items data scratch out ioff doff rs payload) p operand := by
  cases operand with
  | fetch => exact True.intro
  | read addr width =>
    refine ⟨h.1, fun lane inside => ⟨measure_footprint_to_encode (h.2 lane inside).1, ?_⟩⟩
    rcases (h.2 lane inside).2 with args | header | stack | ⟨r, member, covered⟩
    · exact Or.inl args
    · exact Or.inr (Or.inl (Or.inl header))
    · exact Or.inr (Or.inr (Or.inl stack))
    · have same : r = scratch := List.mem_singleton.mp member
      exact Or.inr (Or.inr (Or.inr ⟨r, by simp [Call.mutableRegions, same], covered⟩))
  | write addr width =>
    refine ⟨h.1, fun lane inside => ?_⟩
    rcases h.2 lane inside with stack | ⟨r, member, covered⟩
    · exact Or.inl stack
    · have same : r = scratch := List.mem_singleton.mp member
      exact Or.inr ⟨r, by simp [Call.mutableRegions, same], covered⟩

theorem measure_authorized_to_encode {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {rows : List (CPU × Op)}
    (authorized : AuthorizedRows (.measure items data scratch ioff doff rs payload) p rows) :
    AuthorizedRows (.encode items data scratch out ioff doff rs payload) p rows :=
  fun row observed operand requested => measure_access_to_encode (authorized row observed operand requested)

theorem measure_history_to_encode {p : Placement} {items data scratch out : Region}
    {ioff doff : Nat} {rs : Array Record} {payload : ByteArray} {events : List Event}
    {before after : List Addr} (inclusion : before ⊆ after)
    (history : ReadsAfterWrites (.measure items data scratch ioff doff rs payload) p before events) :
    ReadsAfterWrites (.encode items data scratch out ioff doff rs payload) p after events := by
  induction events generalizing before after with
  | nil => exact True.intro
  | cons current later ih =>
    refine ⟨?_, ih (by
      intro a earlier
      rcases List.mem_append.mp earlier with new | old
      · exact List.mem_append_left _ new
      · exact List.mem_append_right _ (inclusion old)) history.2⟩
    intro addr observed
    rcases history.1 addr observed with arg | header | link | write
    · exact Or.inl arg
    · exact Or.inr (Or.inl (Or.inl header))
    · exact Or.inr (Or.inr (Or.inl link))
    · exact Or.inr (Or.inr (Or.inr (inclusion write)))

#print axioms measure_authorized_to_encode
#print axioms measure_history_to_encode

end Rlp.RISCV64
