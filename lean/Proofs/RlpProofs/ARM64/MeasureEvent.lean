import RlpProofs.ARM64.Native

namespace Rlp.ARM64
open Rlp.Baseline (Event)

def measureByteRange (start : Addr) (bytes : Nat) : List Addr :=
  (List.range bytes).map fun lane => start + BitVec.ofNat 64 lane

/-- Measure header and capacity events, whose observation has fixed fetch
width and no architecture-specific value-sensitive timing operand. -/
def measureEvent (pc sp : Addr) (reads : List Addr := []) : Event :=
  { pc, sp, reads, fetched := measureByteRange pc 4, writes := [], timingInputs := [] }

end Rlp.ARM64
