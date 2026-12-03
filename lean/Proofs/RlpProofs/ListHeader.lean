import RlpReference.Types
import EthLib.Base.Proofs.ByteOrder

namespace Rlp.Reference
open EthLib.Base.ByteOrder

/-- The encode loop knows a list's total encoded length. It tries the long
header widths in increasing order to recover the payload length. -/
def inferLengthWidth (total guess : Nat) : Nat :=
  if guess ≥ 8 ∨ total - 1 - guess < 256^guess then guess
  else inferLengthWidth total (guess + 1)
termination_by 8 - guess

theorem prefix_long {n : Nat} (long : 56 ≤ n) : prefixSize n = 1 + byteLength n := by
  rw [prefixSize, if_neg (by omega), byteLength_of_ne_zero (by omega)]
  omega

theorem short_list_iff (n : Nat) : prefixSize n + n ≤ 56 ↔ n < 56 := by
  unfold prefixSize
  split <;> omega

theorem inferLengthWidth_correct {n guess : Nat} (long : 56 ≤ n) (fits : n < wordLimit)
    (g : guess ≤ byteLength n) :
    inferLengthWidth (prefixSize n + n) guess = byteLength n := by
  rw [inferLengthWidth]
  have maxWidth : byteLength n ≤ 8 := byteLength_le_of_lt (show n < 256^8 from fits)
  rw [prefix_long long]
  by_cases eq : guess = byteLength n
  · rw [eq, if_pos]; exact Or.inr (by have := lt_byteLength n; omega)
  · have lower : 256^guess ≤ n :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : guess ≤ byteLength n - 1))
        (pow_byteLength_sub_one_le (by omega))
    rw [if_neg (by omega)]
    rw [← prefix_long long]
    exact inferLengthWidth_correct (guess := guess+1) long fits (by omega)
termination_by 8 - guess
decreasing_by omega

theorem recover_list_payload {n : Nat} (long : 56 ≤ n) (fits : n < wordLimit) :
    let total := prefixSize n + n
    let width := inferLengthWidth total 1
    total - 1 - width = n := by
  have positive := byteLength_pos (show n ≠ 0 by omega)
  dsimp
  rw [inferLengthWidth_correct long fits positive, prefix_long long]
  omega

end Rlp.Reference
