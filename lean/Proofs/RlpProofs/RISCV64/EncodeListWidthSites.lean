import RlpProofs.RISCV64.EncodeWidthMath
import RlpProofs.RISCV64.MeasurePreserves
import RlpProofs.ListHeader

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open EthLib.Base.ByteOrder (byteLength byteLength_pos)
open Rlp.Reference (prefixSize wordLimit)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

private abbrev scalar (i : Instruction) : Op := .core (.core (.core (.scalar i)))

def encodeListWidthEnter : List (Nat × Op) :=
  [(0xfc, scalar ⟨.addi 7 0 1,2⟩)]

def encodeListWidthCandidate : List (Nat × Op) :=
  [ (0xfe, .core (.core (.core (.sub 28 14 7))))
  , (0x102, scalar ⟨.addi 28 28 (-1#64),2⟩)
  , (0x104, scalar ⟨.addi 6 0 8,2⟩)
  , (0x106, scalar ⟨.branch .eq 7 6 20,4⟩) ]

def encodeListWidthTest : List (Nat × Op) :=
  [ (0x10a, scalar ⟨.slli 29 7 3,4⟩)
  , (0x10e, .shiftRight 30 28 29)
  , (0x112, scalar ⟨.branch .eq 30 0 8,4⟩) ]

def encodeListWidthAdvance : List (Nat × Op) :=
  [ (0x116, scalar ⟨.addi 7 7 1,2⟩)
  , (0x118, scalar ⟨.jump (-26#64),2⟩) ]

theorem encode_list_width_sites :
    ∀ row ∈ encodeListWidthEnter ++ encodeListWidthCandidate ++ encodeListWidthTest ++
        encodeListWidthAdvance, Routine.encode.opAt row.1 = some row.2 := by
  have checked : (encodeListWidthEnter ++ encodeListWidthCandidate ++ encodeListWidthTest ++
      encodeListWidthAdvance).all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)

theorem list_width_candidate_fits {payload guess : Nat} (long : 56 ≤ payload) (fits : payload < wordLimit)
    (positive : 0 < guess) (bound : guess ≤ byteLength payload) :
    let total := prefixSize payload + payload
    1 + guess ≤ total ∧
      (guess = 8 ∨ (total - 1 - guess < 256^guess)) ↔ guess = byteLength payload := by
  dsimp only
  rw [Rlp.Reference.prefix_long long]
  have enough : 1 + guess ≤ 1 + byteLength payload + payload := by omega
  simp only [enough, true_and]
  have maxWidth : byteLength payload ≤ 8 :=
    EthLib.Base.ByteOrder.byteLength_le_of_lt (show payload < 256^8 from fits)
  constructor
  · rintro (max | finished)
    · omega
    · by_contra different
      have previous : guess ≤ byteLength payload - 1 := by omega
      have tooFew : 256^guess ≤ payload := Nat.le_trans
        (Nat.pow_le_pow_right (by decide) previous)
        (EthLib.Base.ByteOrder.pow_byteLength_sub_one_le (by omega))
      omega
  · intro complete
    apply Or.inr
    rw [complete, show 1 + byteLength payload + payload - 1 - byteLength payload = payload by omega]
    exact EthLib.Base.ByteOrder.lt_byteLength payload

#print axioms encode_list_width_sites
#print axioms list_width_candidate_fits

end Rlp.RISCV64
