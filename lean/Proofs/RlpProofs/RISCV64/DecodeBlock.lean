import RlpProofs.RISCV64.ControlPath

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Instruction)

namespace DecodeBlock

set_option maxRecDepth 32768

abbrev WordOp := Crypto.HMACSHA256.RISCV64.Op

abbrev liftOp (i : WordOp) : Op := .core (.core (.core i))

def sites (off : Nat) : List WordOp → List (Nat × Op)
  | [] => []
  | i::rest => (off,liftOp i)::sites (off + Crypto.HMACSHA256.RISCV64.Op.width i) rest

private def advances : WordOp → Bool
  | .scalar ⟨.branch ..,_⟩ | .scalar ⟨.jump ..,_⟩ | .scalar ⟨.ret,_⟩ | .jal .. => false
  | _ => true

/-- A decoder basic block has no internal jumps. Its final instruction may
select any actual architecture-defined successor. -/
def linear : List WordOp → Bool
  | [] | [_] => true
  | i::j::rest => advances i && linear (j::rest)

private theorem advance_pc (i : WordOp) (ordinary : advances i = true) (s : CPU) :
    ((liftOp i).step s).pc = s.pc+BitVec.ofNat 64 i.width := by
  cases i with
  | scalar inst => obtain ⟨op,w⟩ := inst; cases op <;> first | rfl | contradiction
  | sub d x y => rfl
  | lui d v => rfl
  | jal d imm => contradiction

/-- The symbolic block has a certified path at the exact compressed or
uncompressed instruction offsets of the linked decoder. -/
theorem control {base : Addr} (ops : List WordOp) (off : Nat) (s : CPU)
    (pc : s.pc = Routine.decode.address base+BitVec.ofNat 64 off)
    (checked : ∀ row ∈ sites off ops, Routine.decode.opAt row.1 = some row.2)
    (aligned : linear ops = true) :
    ControlPath .decode base s (positionRows s (sites off ops)) (applySites s (sites off ops)) := by
  induction ops generalizing off s with
  | nil => exact .nil _
  | cons i rest ih =>
    apply ControlPath.cons pc (checked _ List.mem_cons_self)
    cases rest with
    | nil => exact .nil _
    | cons j tail =>
      have ⟨step,internal⟩ := Bool.and_eq_true_iff.mp aligned
      apply ih _ _ _ (fun row h => checked row (List.mem_cons_of_mem _ h)) internal
      rw [advance_pc _ step,pc,BitVec.ofNat_add,BitVec.add_assoc]

end DecodeBlock
end Rlp.RISCV64
