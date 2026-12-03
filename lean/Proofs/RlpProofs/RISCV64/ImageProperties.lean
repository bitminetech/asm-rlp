import RlpProofs.RISCV64.Execution

namespace Rlp.RISCV64

open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem Routine.valid (r : Routine) : r.Valid := by
  have checked : (r.instructions.all fun bytes => (decodeChunk bytes).any Op.valid) = true := by
    cases r <;> decide +kernel
  exact fun _ member => List.all_eq_true.mp checked _ member

private def packedChunk (chunk : Array UInt8) : Bool :=
  chunk.size == if (chunk[1]!.toBitVec ++ chunk[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2

theorem Routine.packed (r : Routine) : ∀ c ∈ r.instructions, ChunkPacked c := by
  have checked : r.instructions.all packedChunk = true := by cases r <;> decide +kernel
  intro c member
  exact beq_iff_eq.mp (List.all_eq_true.mp checked c member)

def Op.flow (off : Nat) (op : Op) : Crypto.HMACSHA256.Flow :=
  match op with
  | .core (.core (.core (.scalar ⟨.branch _ _ _ d, _⟩))) => .branch (off + d.toInt)
  | .core (.core (.core (.scalar ⟨.jump d, _⟩))) => .jump (off + d.toInt)
  | .core (.core (.core (.scalar ⟨.ret, _⟩))) => .ret
  | .core (.core (.core (.jal _ d))) => .call (off + d.toInt)
  | _ => .next

def Routine.calls (r : Routine) : List Int :=
  match r with
  | .encodeSize | .encode => [Int.ofNat measureOffset]
  | _ => []

/-- Fallthrough, branch, and jump destinations must be local instruction starts.
    Both wrappers have a single call to the linked measure routine. -/
def Routine.validFlow (r : Routine) : Bool :=
  match r.sites with
  | none => false
  | some sites =>
    let hasSite (target : Int) := sites.any fun site => Int.ofNat r.offset + site.1 == target
    let calls := sites.filterMap fun (off, op) =>
      match op.flow (r.offset + off) with
      | .call target => some target
      | _ => none
    calls == r.calls && sites.all (fun (off, op) =>
      let next := hasSite (Int.ofNat r.offset + off + op.width)
      match op.flow (r.offset + off) with
      | .branch target => next && hasSite target
      | .jump target => hasSite target
      | .ret => true
      | _ => next)

theorem Routine.flow_checked (r : Routine) : r.validFlow = true := by
  cases r <;> decide +kernel

#print axioms Routine.valid
#print axioms Routine.packed
#print axioms Routine.flow_checked

end Rlp.RISCV64
