import RlpProofs.RISCV64.EncodeRegisterFrame
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (instructionAt)

set_option maxHeartbeats 1200000

private theorem encode_stack_change_site {off : Nat} {op : Op}
    (site : Routine.encode.opAt off = some op) (writes : 2#5 ∈ encodeWrites op) :
    off = 0 ∨ off = 0x150 := by
  have checked : (Routine.encode.sites.getD []).all (fun p =>
      decide (2#5 ∉ encodeWrites p.2 ∨ p.1 = 0 ∨ p.1 = 0x150)) = true :=
    by decide +kernel
  unfold Routine.opAt instructionAt at site
  obtain ⟨sites, present, look⟩ := Option.bind_eq_some_iff.mp site
  obtain ⟨pair, selected, value⟩ := Option.bind_eq_some_iff.mp look
  have pairEq : pair = (off,op) :=
    Prod.ext (by simpa using List.find?_some selected) (Option.some.inj value)
  rw [present] at checked
  have member := List.mem_of_find?_eq_some selected
  have yes := of_decide_eq_true (List.all_eq_true.mp checked pair member)
  rw [pairEq] at yes
  exact yes.resolve_left (fun no => no writes)

theorem ControlPath.encode_body_observed_sp {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .encode base s rows out)
    (body : ∀ event ∈ blockObservations rows,
      event.pc ≠ Routine.encode.address base ∧
      event.pc ≠ Routine.encode.address base + 0x150#64) :
    ∀ row ∈ rows, row.1.reg 2#5 = s.reg 2#5 := by
  induction path with
  | nil => simp
  | @cons before _ _ off op pc site _ ih =>
    intro row member
    rcases List.mem_cons.mp member with same | later
    · subst row; rfl
    · have head := body _ List.mem_cons_self
      have noSP : 2#5 ∉ encodeWrites op := by
        intro changes
        rcases encode_stack_change_site site changes with rfl | rfl
        · apply head.1
          change before.pc = _
          simpa using pc
        · exact head.2 pc
      exact (ih (fun event here => body event (List.mem_cons_of_mem _ here)) row later).trans
        (encode_frame_op op before 2#5 noSP)

#print axioms ControlPath.encode_body_observed_sp

end Rlp.RISCV64
