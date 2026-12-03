import RlpProofs.RISCV64.DecodeHeaderRanges
import RlpProofs.RISCV64.DecodeAccessTrace

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr)
open Rlp.Layout (Call)
open Rlp.Baseline (Placement Event)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem header_read_sites (p : DecodePart) (row : Nat × Op) (member : row ∈ p.rows) :
    (row.1 = 0x34 → p = .tag) ∧ (row.1 = 0x7a → p = .singletonByte) ∧ (row.1 = 0xd2 → p = .leadingLengthByte) := by
  let check := fun (r : Nat × Op) =>
    (r.1 != 0x34 || p.offset == DecodePart.tag.offset) &&
    (r.1 != 0x7a || p.offset == DecodePart.singletonByte.offset) &&
    (r.1 != 0xd2 || p.offset == DecodePart.leadingLengthByte.offset)
  have checked : p.rows.all check = true := by cases p <;> decide +kernel
  have atRow := List.all_eq_true.mp checked row member
  dsimp only [check] at atRow
  have unique {a b : DecodePart} (same : a.offset = b.offset) : a = b := by
    cases a <;> cases b <;> first | rfl | contradiction
  refine ⟨?_,?_,?_⟩ <;> intro same <;> apply unique <;> simp [same] at atRow <;> tauto

private theorem grant_fixed {c : Call} {place : Placement} {base source : Addr} {pos stop : Nat}
    {prior : List Addr} {i : Option Nat} {p : DecodePart}
    (wire : ∀ j, j < stop → place.footprint c (source+BitVec.ofNat 64 j) ∧ c.inputReadable (source+BitVec.ofNat 64 j))
    (range : HeaderReadRange pos stop i p) : DecodeGrants c place prior (headerFixedEvents base source pos [p]) := by
  apply DecodeGrants.of_events
  intro e member
  simp only [headerFixedEvents,List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
  obtain ⟨row,seen,rfl⟩ := List.mem_map.mp member
  obtain ⟨tag,one,leading⟩ := header_read_sites p row seen
  unfold decodeHeaderSite
  split
  next eq =>
    cases tag eq
    have ⟨held,input⟩ := wire pos range
    exact EventGrant.wire _ _ held input
  next =>
    split
    next eq =>
      have inside : pos+1 < stop := by
        rcases eq with eq | eq
        · rw [one eq] at range; exact range
        · rw [leading eq] at range; exact range
      have ⟨held,input⟩ := wire (pos+1) inside
      exact EventGrant.wire _ _ held input
    next => exact EventGrant.bare _ _ _ _ _

theorem decode_header_grants {c : Call} {place : Placement} {base source : Addr} {pos stop : Nat}
    {prior : List Addr} {digit : Option Nat} {parts : List DecodePart}
    (wire : ∀ j, j < stop → place.footprint c (source+BitVec.ofNat 64 j) ∧ c.inputReadable (source+BitVec.ofNat 64 j))
    (ranges : HeaderRanges pos stop digit parts) :
    DecodeGrants c place prior (headerTrace base source pos digit parts) := by
  induction parts generalizing digit with
  | nil => exact .nil _ _ _
  | cons p tail ih =>
    obtain ⟨range,more⟩ := ranges
    rw [headerTrace]
    apply DecodeGrants.append _ (ih more)
    split
    next eq =>
      subst p
      obtain ⟨j,rfl,small⟩ := range
      obtain ⟨held,input⟩ := wire j small
      apply DecodeGrants.of_events
      intro e h
      simp only [lengthDigitTrace,Option.getD_some,List.append_nil,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> first | apply EventGrant.bare | exact EventGrant.wire _ _ held input
    next => exact grant_fixed wire range

end Rlp.RISCV64
