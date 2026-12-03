import RlpProofs.EncodeWorkBound
import RlpProofs.WorkBound
import RlpReference.Layout

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference
open Crypto.Baseline (Region)

/-- Each native visit has a fixed header/dispatch bound plus the conservative
word-and-tail copy cost of that particular byte-string record. -/
def encodeRecordCost (records : Array Record) (i : Nat) : Nat :=
  160 + 5 * recordCopyBytes (recordAt records i)

theorem encode_instruction_budget {records : Array Record} {bytes : ByteArray}
    (items data scratch output : Region) (itemsOffset dataOffset : Nat)
    (wellFormed : WellFormed records bytes) :
    let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
    64 + (15 + 24*records.size + 9*childIterations records records.size) + 2 +
      ((List.range' 0 records.size).map (encodeRecordCost records)).sum ≤ call.instructionBound := by
  have bounded := encode_cost_bound records (encodeRecordCost records) 160 5 (fun _ _ => Nat.le_refl _)
  have reversePass := total_child_iterations wellFormed
  change _ ≤ 2048 * (1+records.size +
    records.foldl (fun n r => if r.kind = .bytes then n + r.length else n) 0)
  omega

end Rlp.ARM64
