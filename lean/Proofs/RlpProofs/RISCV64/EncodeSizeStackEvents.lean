import RlpProofs.RISCV64.EncodeSizeStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Baseline (Event StackAccess)

theorem stack_access_live_frame {stack : Region} {e : Event}
    (atBase : e.sp = stack.base) (rest : List Event) : StackAccess stack e rest := by
  unfold StackAccess
  have low : (e.sp - stack.base).toNat = 0 := by rw [atBase, BitVec.sub_self]; rfl
  simp [low]

theorem stack_access_no_data {stack : Region} {e : Event}
    (atTop : e.sp = stack.base + BitVec.ofNat 64 stack.bytes)
    (sizeFits : stack.bytes < 2^64) (noData : e.reads ++ e.writes = []) (rest : List Event) :
    StackAccess stack e rest := by
  unfold StackAccess
  constructor
  · rw [atTop, BitVec.add_comm stack.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt sizeFits]
  · intro addr seen _
    rw [noData] at seen
    cases seen

#print axioms stack_access_live_frame
#print axioms stack_access_no_data

end Rlp.RISCV64
