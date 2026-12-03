import RlpProofs.RISCV64.EncodeFunctional
import RlpProofs.PublicSizing
import RlpProofs.MeasureWrittenRange

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Authority Region Memory Preserves)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

theorem encode_call {c : Call} (h : Rlp.Baseline.function c = .encode) :
    ∃ items data scratch out io bo rs bytes, c = .encode items data scratch out io bo rs bytes := by
  cases c <;> simp [Rlp.Baseline.function] at h
  exact ⟨_,_,_,_,_,_,_,_,rfl⟩

private theorem encode_public_metadata {out : Region} {a b : Memory} {x y : ByteArray}
    (sameSize : x.size = y.size) (left : ByteListAt a out 24 x) (right : ByteListAt b out 24 y)
    (j : Nat) (inside : j < 16) :
    a (out.base + BitVec.ofNat 64 (8 + j)) = b (out.base + BitVec.ofNat 64 (8 + j)) := by
  by_cases first : j < 8
  · exact (left.1.2.2.2.2.1.2 ⟨j,first⟩).trans (right.1.2.2.2.2.1.2 ⟨j,first⟩).symm
  · let lane : Fin 8 := ⟨j-8,by omega⟩
    have leftWord := left.1.2.2.2.2.2.2 lane
    have rightWord := right.1.2.2.2.2.2.2 lane
    rw [sameSize] at leftWord
    have offset : 16 + lane.val = 8 + j := by
      change 16 + (j-8) = 8 + j
      omega
    simpa only [offset] using leftWord.trans rightWord.symm

theorem encode_public_output_field :
    ∀ c d p auth s u ex ey, Rlp.Baseline.Entry target .encode c p auth s →
    Rlp.Baseline.Entry target .encode d p auth u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p auth ex c.instructionBound s = some (x, tx) →
      target.run p auth ey d.instructionBound u = some (y, ty) →
      ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬ c.permitsSecretOutput addr →
        target.memory s addr = target.memory u addr → target.memory x addr = target.memory y addr := by
  intro c d p auth s u ex ey left right same keepL keepR x tx y ty ranL ranR region member a inside secret entrySame
  obtain ⟨items, source, scratch, out, io, bo, rs, l, rfl⟩ := encode_call left.1
  obtain ⟨items', source', scratch', out', io', bo', rs', r, rfl⟩ := encode_call right.1
  simp only [Call.samePublic,Prod.mk.injEq] at same
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,shape⟩ := same
  obtain ⟨x',_,nativeL,_,_,resultL,_,_,_,_,measuredL,scratchL,failedL,frameL,_⟩ :=
    encode_functional left.2.1 left.2.2.1 left.2.2.2.2 left.2.2.2.1 keepL
  obtain ⟨y',_,nativeR,_,_,resultR,_,_,_,_,measuredR,scratchR,failedR,frameR,_⟩ :=
    encode_functional right.2.1 right.2.2.1 right.2.2.2.2 right.2.2.2.1 keepR
  have sameX : x = x' := congrArg Prod.fst (Option.some.inj (ranL.symm.trans nativeL))
  have sameY : y = y' := congrArg Prod.fst (Option.some.inj (ranR.symm.trans nativeR))
  subst x'
  subst y'
  simp only [Call.mutableRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with sameRegion | sameRegion
  · subst region
    have cutoff : measureCallCutoff rs l scratch.bytes = measureCallCutoff rs r scratch.bytes := by
      simp only [measureCallCutoff,cutoff_public shape]
    rw [← cutoff] at measuredR scratchR
    by_cases written : writtenSlotRange scratch.base (measureCallCutoff rs l scratch.bytes) rs.size a
    · obtain ⟨i,lower,upper,lane,valid,rfl⟩ := written
      have sameValue : subtreeLength rs l i = subtreeLength rs r i := by
        simp only [subtreeLength,public_lengths shape]
      have wordL := (measuredL i lower upper).2 ⟨lane,valid⟩
      have wordR := (measuredR i lower upper).2 ⟨lane,valid⟩
      rw [sameValue] at wordL
      exact wordL.trans wordR.symm
    · exact (scratchL a inside written).trans (entrySame.trans (scratchR a inside written).symm)
  · subst region
    have checkedL : WellFormed rs l := left.2.1.1.2.2.1
    have checkedR : WellFormed rs r := right.2.1.1.2.2.1
    have sameResult := public_encode_observation shape checkedL checkedR scratch.bytes out.bytes
    cases resultLeft : rlp_encode rs l scratch.bytes out.bytes with
    | error err =>
      cases resultRight : rlp_encode rs r scratch.bytes out.bytes with
      | error fault =>
        have sameFault : err = fault := by simpa [resultLeft,resultRight,Except.map] using sameResult
        exact (failedL err resultLeft a inside).trans (entrySame.trans (failedR fault resultRight a inside).symm)
      | ok result =>
        simp [resultLeft,resultRight,Except.map] at sameResult
    | ok payloadL =>
      cases resultRight : rlp_encode rs r scratch.bytes out.bytes with
      | error fault =>
        simp [resultLeft,resultRight,Except.map] at sameResult
      | ok payloadR =>
        have sameSize : payloadL.size = payloadR.size := by simpa [resultLeft,resultRight,Except.map] using sameResult
        simp only [Call.resultAt,resultLeft] at resultL
        simp only [Call.resultAt,resultRight] at resultR
        have outputL := (show target.status x = 0 ∧ ByteListAt (target.memory x) out 24 payloadL from resultL).2
        have outputR := (show target.status y = 0 ∧ ByteListAt (target.memory y) out 24 payloadR from resultR).2
        by_cases metadata : ∃ j < 16, a = out.base + BitVec.ofNat 64 (8 + j)
        · obtain ⟨j,bounded,rfl⟩ := metadata
          exact encode_public_metadata sameSize outputL outputR j bounded
        · have outsideL (j : Nat) (within : j < payloadL.size) :
              a ≠ out.base + 24#64 + BitVec.ofNat 64 j := by
            intro equal
            apply secret
            refine ⟨payloadL,resultLeft,?_⟩
            rw [equal]
            have outLimit : out.base.toNat + out.bytes ≤ 2^64 := outputL.1.1.1
            have payloadLimit := outputL.1.2.2.2.1
            have good : (Region.mk (out.base + 24#64) payloadL.size).Valid := by
              change (out.base + 24#64).toNat + payloadL.size ≤ 2^64
              rw [BitVec.toNat_add]
              change (out.base.toNat + 24) % (2^64) + payloadL.size ≤ _
              have strict : out.base.toNat + 24 < 2^64 := by omega
              rw [Nat.mod_eq_of_lt strict]
              omega
            exact caller_region_contains_offset _ good j within
          have outsideR (j : Nat) (within : j < payloadR.size) :
              a ≠ out.base + 24#64 + BitVec.ofNat 64 j :=
            outsideL j (by rwa [sameSize])
          have noMeta : ∀ j < 16, a ≠ out.base + BitVec.ofNat 64 (8 + j) :=
            fun j hj eq => metadata ⟨j,hj,eq⟩
          exact (frameL payloadL resultLeft a inside noMeta outsideL).trans
            (entrySame.trans (frameR payloadR resultRight a inside noMeta outsideR).symm)

#print axioms encode_public_output_field

end Rlp.RISCV64
