import RlpProofs.WorkBound
import RlpReference.Layout

namespace Rlp.ARM64

open Rlp.Reference Rlp.Layout Crypto.Baseline

/-- A local measurement path needs at most twenty-four record instructions,
plus nine instructions for each direct-child visit. The fixed cost covers
the caller setup and return. This bound is linear even for deeply nested RLP. -/
def measureTraceBudget (records : Array Record) : Nat :=
  15 + 24 * records.size + 9 * childIterations records records.size

theorem measure_trace_budget_le {records : Array Record} {bytes : ByteArray}
    (wf : WellFormed records bytes) (items data scratch : Region) (itemsOffset dataOffset : Nat) :
    measureTraceBudget records ≤
      (Call.measure items data scratch itemsOffset dataOffset records bytes).instructionBound := by
  have children := total_child_iterations wf
  simp only [measureTraceBudget, Call.instructionBound]
  omega

end Rlp.ARM64
