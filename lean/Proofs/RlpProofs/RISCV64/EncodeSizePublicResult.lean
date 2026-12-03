import RlpProofs.RISCV64.EncodeSizeFunctional
import RlpProofs.PublicSizing

namespace Rlp.RISCV64

open Crypto.Baseline (Authority Preserves Memory)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement Event)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem encode_size_call {c : Call} (h : Rlp.Baseline.function c = .encodeSize) :
    ∃ i d s o io doff rs data, c = .encodeSize i d s o io doff rs data := by
  cases c <;> simp [Rlp.Baseline.function] at h
  exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem encode_size_public_status {c d : Call} {p : Placement} {auth : Authority} {s u : State}
    {ex ey : Nat → Memory → Memory}
    (left : Rlp.Baseline.Entry target .encodeSize c p auth s)
    (right : Rlp.Baseline.Entry target .encodeSize d p auth u)
    (same : c.samePublic d)
    (heldLeft : Preserves (p.footprint c) ex) (heldRight : Preserves (p.footprint d) ey)
    {x y : State} {tx ty : List Event}
    (leftRun : target.run p auth ex c.instructionBound s = some (x, tx))
    (rightRun : target.run p auth ey d.instructionBound u = some (y, ty)) :
    target.status x = target.status y := by
  obtain ⟨items, source, scratch, out, io, bo, rs, a, rfl⟩ := encode_size_call left.1
  obtain ⟨items', source', scratch', out', io', bo', rs', b, rfl⟩ := encode_size_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, shape⟩ := same
  obtain ⟨x', _, leftActual, _, _, leftResult, _⟩ :=
    encode_size_functional left.2.1 left.2.2.1 left.2.2.2.2 left.2.2.2.1 heldLeft
  obtain ⟨y', _, rightActual, _, _, rightResult, _⟩ :=
    encode_size_functional right.2.1 right.2.2.1 right.2.2.2.2 right.2.2.2.1 heldRight
  have xEq : x = x' := congrArg Prod.fst (Option.some.inj (leftRun.symm.trans leftActual))
  have yEq : y = y' := congrArg Prod.fst (Option.some.inj (rightRun.symm.trans rightActual))
  subst x'
  subst y'
  have shared := public_encode_size shape scratch.bytes
  simp only [Call.resultAt, shared] at leftResult rightResult
  cases expected : rlp_encode_size rs b scratch.bytes with
  | ok value =>
    rw [expected] at leftResult rightResult
    exact (show target.status x = 0 ∧ WordAt (target.memory x) out.base 0 value from leftResult).1.trans
      (show target.status y = 0 ∧ WordAt (target.memory y) out.base 0 value from rightResult).1.symm
  | error failure =>
    rw [expected] at leftResult rightResult
    exact (show target.status x = failure.code from leftResult).trans
      (show target.status y = failure.code from rightResult).symm


theorem encode_size_frame_field :
    ∀ c p a s, Rlp.Baseline.Entry target .encodeSize c p a s →
    ∀ final trace, target.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ addr, ¬ p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬ w.Contains addr) →
      target.memory final addr = target.memory s addr := by
  intro c p a s entry final trace run addr outsideStack outside
  obtain ⟨items, data, scratch, out, io, bo, rs, bytes, rfl⟩ := encode_size_call entry.1
  obtain ⟨expected, observations, actual, _, _, _, _, _, _, frame, _⟩ :=
    encode_size_functional entry.2.1 entry.2.2.1 entry.2.2.2.2 entry.2.2.2.1
      (advance := fun _ m => m) (fun _ _ _ _ => rfl)
  have same : final = expected := congrArg Prod.fst (Option.some.inj (run.symm.trans actual))
  subst expected
  exact frame rfl addr outsideStack (outside scratch (by simp [Call.mutableRegions]))
    (outside out (by simp [Call.mutableRegions]))

theorem encode_size_public_output_field :
    ∀ c d p auth s u ex ey, Rlp.Baseline.Entry target .encodeSize c p auth s →
    Rlp.Baseline.Entry target .encodeSize d p auth u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p auth ex c.instructionBound s = some (x, tx) →
      target.run p auth ey d.instructionBound u = some (y, ty) →
      ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬ c.permitsSecretOutput addr →
        target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p auth s u ex ey left right same keepL keepR x tx y ty ranL ranR region member addr inside _ entrySame
  obtain ⟨items, source, scratch, out, io, bo, rs, a, rfl⟩ := encode_size_call left.1
  obtain ⟨items', source', scratch', out', io', bo', rs', b, rfl⟩ := encode_size_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, shape⟩ := same
  obtain ⟨x', _, leftActual, _, _, leftResult, _, _, _, _, wordsL, untouchedL, failedL, _⟩ :=
    encode_size_functional left.2.1 left.2.2.1 left.2.2.2.2 left.2.2.2.1 keepL
  obtain ⟨y', _, rightActual, _, _, rightResult, _, _, _, _, wordsR, untouchedR, failedR, _⟩ :=
    encode_size_functional right.2.1 right.2.2.1 right.2.2.2.2 right.2.2.2.1 keepR
  have xEq : x = x' := congrArg Prod.fst (Option.some.inj (ranL.symm.trans leftActual))
  have yEq : y = y' := congrArg Prod.fst (Option.some.inj (ranR.symm.trans rightActual))
  subst x'
  subst y'
  simp only [Call.mutableRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with sameRegion | sameRegion
  · subst region
    have cutoff : measureCallCutoff rs a scratch.bytes = measureCallCutoff rs b scratch.bytes := by
      simp only [measureCallCutoff, cutoff_public shape]
    rw [← cutoff] at wordsR untouchedR
    by_cases written : writtenSlotRange scratch.base (measureCallCutoff rs a scratch.bytes) rs.size addr
    · obtain ⟨j, lower, upper, lane, laneIn, rfl⟩ := written
      have shared : subtreeLength rs a j = subtreeLength rs b j := by
        simp only [subtreeLength, public_lengths shape]
      have aWord := (wordsL j lower upper).2 ⟨lane, laneIn⟩
      have bWord := (wordsR j lower upper).2 ⟨lane, laneIn⟩
      rw [shared] at aWord
      exact aWord.trans bWord.symm
    · exact (untouchedL addr inside written).trans (entrySame.trans (untouchedR addr inside written).symm)
  · subst region
    have shared := public_encode_size shape scratch.bytes
    cases result : rlp_encode_size rs a scratch.bytes with
    | error err =>
      have onRight : rlp_encode_size rs b scratch.bytes = .error err := shared.symm.trans result
      exact (failedL err result addr inside).trans (entrySame.trans (failedR err onRight addr inside).symm)
    | ok value =>
      have onRight : rlp_encode_size rs b scratch.bytes = .ok value := shared.symm.trans result
      have len : out.bytes = 8 := left.2.1.2.2.2
      have in8 : out.base.toNat ≤ addr.toNat ∧ addr.toNat < out.base.toNat + 8 := by
        simpa [Crypto.Baseline.Region.Contains, len] using inside
      let lane : Fin 8 := ⟨addr.toNat - out.base.toNat, by omega⟩
      have addrEq : out.base + BitVec.ofNat 64 lane.val = addr := by
        apply BitVec.eq_of_toNat_eq
        have small : lane.val < 2^64 := by have := lane.isLt; omega
        have exactNat : out.base.toNat + lane.val = addr.toNat := by
          change out.base.toNat + (addr.toNat - out.base.toNat) = _
          omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exactNat, Nat.mod_eq_of_lt addr.isLt]
      simp only [Call.resultAt, result] at leftResult
      simp only [Call.resultAt, onRight] at rightResult
      have onX := (show target.status x = 0 ∧ WordAt (target.memory x) out.base 0 value from leftResult).2.2 lane
      have onY := (show target.status y = 0 ∧ WordAt (target.memory y) out.base 0 value from rightResult).2.2 lane
      simpa only [Nat.zero_add, addrEq] using onX.trans onY.symm

#print axioms encode_size_public_status
#print axioms encode_size_frame_field
#print axioms encode_size_public_output_field

end Rlp.RISCV64
