import RlpModels.RISCV64.Image
import Proofs.RISCV64.SailOperandProof

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU Reg)
open Crypto.RISCV64.SailPort
open LeanRV64D

/-- The inherited scalar instruction forms and RLP's variable right shift. -/
inductive Op where
  | core (op : Crypto.Poly1305.RISCV64.Op)
  | shiftRight (dst src count : Reg)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .shiftRight .. => 4

def Op.step : Op → CPU → CPU
  | .core op, s => op.step s
  | .shiftRight d x y, s => (s.advance 4).put d (s.reg x >>> ((s.reg y).setWidth 6).toNat)

def Op.accesses : Op → CPU → List Access
  | .core op, s => op.accesses s
  | .shiftRight .., s => [.fetch s.pc 4]

def Op.valid : Op → Bool
  | .core op => validPoly op
  | .shiftRight .. => true

private def field (word offset size : Nat) : Nat :=
  (word >>> offset) % 2 ^ size

def decodeChunk (bytes : Array UInt8) : Option Op := do
  if bytes.size = 4 then
    let word := (Crypto.RISCV64.littleWord (fun i => bytes[i]!.toBitVec) 0).toNat
    if word % 128 = 0x33 ∧ field word 12 3 = 5 ∧ field word 25 7 = 0 then
      return .shiftRight (BitVec.ofNat 5 (field word 7 5))
        (BitVec.ofNat 5 (field word 15 5)) (BitVec.ofNat 5 (field word 20 5))
  return .core (← Crypto.Poly1305.RISCV64.decodeChunk bytes)

def project (decoded : Nat × instruction) : Option Op := do
  match decoded.2 with
  | .RTYPE (y, x, d, .SRL) => return .shiftRight (index d) (index x) (index y)
  | _ => return .core (← polyInstruction decoded)

theorem Op.retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
    (board : ScalarBoard m) (state : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : op.valid = true) (memory : OperandMemory s (op.accesses s))
    (projection : project (op.width, ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = n at projection ⊢
  unfold project at projection
  split at projection
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases y
    cases x
    cases d
    subst n
    exact retireGpr_to m s state 4 _ _ _ (run_RTYPE _ s (state.regs.next _) _ _ _ .SRL)
  next =>
    cases h : polyInstruction (n, ast) with
    | none => simp [h] at projection
    | some inner =>
      have eq : Op.core inner = op := by simpa [h] using projection
      subst op
      subst n
      exact polyOperand_retire board state even valid memory h

end Rlp.RISCV64
