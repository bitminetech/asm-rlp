import RlpProofs.ARM64.EncodeListFit

namespace Rlp.ARM64
open Rlp.Reference EthLib.Base.ByteOrder

/-- The actual encoder's candidate fit test succeeds exactly at the
canonical width while searching from one toward the measured width. -/
theorem encode_list_candidate_iff {payload guess : Nat} (long : 56 ≤ payload)
    (fits : payload < wordLimit) (within : guess ≤ byteLength payload) :
    (8 ≤ guess ∨ prefixSize payload + payload - 1 - guess < 256^guess) ↔
      guess = byteLength payload := by
  have widthBound : byteLength payload ≤ 8 :=
    byteLength_le_of_lt (show payload < 256^8 from fits)
  rw [prefix_long long]
  constructor
  · intro test
    by_contra unequal
    have smaller : guess ≤ byteLength payload - 1 := by omega
    have lower : 256^guess ≤ payload :=
      (Nat.pow_le_pow_right (by decide) smaller).trans (pow_byteLength_sub_one_le (by omega))
    omega
  · intro same
    subst guess
    exact .inr (by have := lt_byteLength payload; omega)

/-- The search skips no candidate width and the accepted candidate
recovers the payload length from the actual measured subtree length. -/
theorem encode_list_candidate_exact {payload guess : Nat} (long : 56 ≤ payload)
    (fits : payload < wordLimit) (within : guess ≤ byteLength payload)
    (accept : 8 ≤ guess ∨ prefixSize payload + payload - 1 - guess < 256^guess) :
    let total := prefixSize payload + payload
    guess = byteLength payload ∧ total - 1 - guess = payload := by
  have equal := (encode_list_candidate_iff long fits within).mp accept
  refine ⟨equal, ?_⟩
  rw [prefix_long long, equal]
  omega

/-- Both native subtractions are nonwrapping for an admitted search
candidate over a long list with a measured representable total. -/
theorem encode_list_candidate_word {payload guess : Nat} (long : 56 ≤ payload)
    (fits : payload < wordLimit) (within : guess ≤ byteLength payload) :
    let total := prefixSize payload + payload
    BitVec.ofNat 64 total - 1#64 - BitVec.ofNat 64 guess =
      BitVec.ofNat 64 (total - 1 - guess) := by
  have widthBound : byteLength payload ≤ 8 :=
    byteLength_le_of_lt (show payload < 256^8 from fits)
  dsimp
  have enough := prefix_long long
  change BitVec.ofNat 64 (prefixSize payload + payload) - BitVec.ofNat 64 1 -
    BitVec.ofNat 64 guess = _
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega),
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]

end Rlp.ARM64
