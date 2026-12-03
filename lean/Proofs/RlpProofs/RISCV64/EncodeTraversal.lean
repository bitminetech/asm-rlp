import RlpProofs.EncodeStream
import RlpProofs.EncodeWorkBound
import RlpProofs.RISCV64.EncodePieceMemory
import RlpProofs.RISCV64.ScopedControl
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

def encodeTraversalBudget (cost : Nat → Nat) (index count : Nat) : Nat :=
  ((List.range' index count).map cost).sum

def encodeTraversalTraceSites (trace : Nat → List MeasureEventSite) (index : Nat) : Nat → List MeasureEventSite
  | 0 => []
  | n + 1 => trace index ++ encodeTraversalTraceSites trace (index+1) n

/-- Assemble actual native iterations. Each iteration supplies its own
certified instruction rows and exact byte write. The traversal composes their
cell frames and accounts for the incremental output cursor. -/
theorem encode_traversal {p : Placement} {c : Call} {piece : Nat → ByteArray}
    {cost : Nat → Nat} {trace : Nat → List MeasureEventSite} {invariant : Nat → CPU → Prop} {stop : Nat}
    (iteration : ∀ i s, i < stop → invariant i s →
      ∃ block next, ControlPath .encode p.code.base s block next ∧
        block.length ≤ cost i ∧ AuthorizedRows c p block ∧ invariant (i+1) next ∧
        next.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 (piece i).size ∧
        EncodePieceMemory (s.reg 10#5) s.mem next.mem (piece i) ∧
        blockObservations block = (trace i).map (MeasureEventSite.atBase (Routine.encode.address p.code.base)))
    (index count : Nat) (s : CPU) (eligible : index + count ≤ stop) (ready : invariant index s)
    (fits : (wireSpan piece index count).size < 2^64) :
    ∃ rows out, ControlPath .encode p.code.base s rows out ∧
      rows.length ≤ encodeTraversalBudget cost index count ∧ AuthorizedRows c p rows ∧
      invariant (index+count) out ∧
      out.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 (wireSpan piece index count).size ∧
      EncodePieceMemory (s.reg 10#5) s.mem out.mem (wireSpan piece index count) ∧
      blockObservations rows = (encodeTraversalTraceSites trace index count).map
        (MeasureEventSite.atBase (Routine.encode.address p.code.base)) := by
  induction count generalizing index s with
  | zero =>
    refine ⟨[],s,.nil s,by simp [encodeTraversalBudget],by simp [AuthorizedRows],
      by simpa only [Nat.add_zero] using ready, ?_, ?_,rfl⟩
    · change s.reg 10#5 = s.reg 10#5 + 0#64
      exact (BitVec.add_zero _).symm
    · exact ⟨fun i => False.elim (Nat.not_lt_zero i.val i.isLt),fun _ _ => rfl⟩
  | succ count ih =>
    obtain ⟨head,mid,lead,maxLead,loanLead,midInv,cursor,first,firstTrace⟩ := iteration index s (by omega) ready
    have sizes : (wireSpan piece index (count+1)).size =
        (piece index).size+(wireSpan piece (index+1) count).size := by
      rw [wireSpan,ByteArray.size_append]
    rw [sizes] at fits
    obtain ⟨tail,out,last,maxLast,loanLast,done,donePtr,second,lastTrace⟩ := ih (index+1) mid (by omega) midInv (by omega)
    refine ⟨head ++ tail,out,lead.append last,?_,loanLead.append loanLast,?_,?_,?_,?_⟩
    · simp only [List.length_append,encodeTraversalBudget] at maxLast ⊢
      rw [List.range'_succ,List.map_cons,List.sum_cons]
      omega
    · rwa [show index+(count+1) = (index+1)+count by omega]
    · rw [donePtr,cursor,BitVec.add_assoc,← BitVec.ofNat_add, sizes]
    · rw [cursor] at second
      rw [wireSpan]
      exact first.append second fits
    · simpa only [encodeTraversalTraceSites,blockObservations,List.map_append] using
        congrArg₂ List.append firstTrace lastTrace

#print axioms encode_traversal

end Rlp.RISCV64
