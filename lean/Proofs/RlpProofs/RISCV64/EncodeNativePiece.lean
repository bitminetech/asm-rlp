import RlpProofs.RISCV64.EncodeTraversal
import RlpProofs.RISCV64.EncodeSitesMembership
import RlpProofs.RISCV64.EncodeBodySites
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Rlp.Baseline (Placement)
open Rlp.Layout (Call)

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

structure EncodePiecePath (c : Call) (p : Placement) (s : CPU) (bytes : ByteArray)
    (exit budget : Nat) (events : List MeasureEventSite) where
  final : CPU
  rows : List (CPU × Op)
  control : ControlPath .encode p.code.base s rows final
  within : rows.length ≤ budget
  grants : AuthorizedRows c p rows
  trace : blockObservations rows = events.map (MeasureEventSite.atBase (Routine.encode.address p.code.base))
  exits : final.pc = Routine.encode.address p.code.base + BitVec.ofNat 64 exit
  cursor : final.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 bytes.size
  memory : EncodePieceMemory (s.reg 10#5) s.mem final.mem bytes
  stable : ∀ r : Reg, r ∉ [5#5,6#5,7#5,10#5,13#5,14#5,15#5,28#5,29#5,30#5] →
    final.reg r = s.reg r

/-- Attach a prefix whose only contribution is control and temporary
registers. The output address and all borrowed memory are unchanged. -/
def EncodePiecePath.prepend {c : Call} {p : Placement} {s next : CPU} {bytes : ByteArray}
    {exit budget prefixBudget : Nat} {prefixRows : List (CPU × Op)}
    {firstEvents events : List MeasureEventSite}
    (later : EncodePiecePath c p next bytes exit budget events)
    (earlier : ControlPath .encode p.code.base s prefixRows next)
    (within : prefixRows.length ≤ prefixBudget) (grants : AuthorizedRows c p prefixRows)
    (history : blockObservations prefixRows = firstEvents.map (MeasureEventSite.atBase (Routine.encode.address p.code.base)))
    (frame : next.mem = s.mem)
    (keep : ∀ r : Reg, r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5] → next.reg r = s.reg r) :
    EncodePiecePath c p s bytes exit (prefixBudget + budget) (firstEvents ++ events) := by
  have dest : next.reg 10#5 = s.reg 10#5 := keep _ (by decide)
  refine {
    final := later.final
    rows := prefixRows ++ later.rows
    control := earlier.append later.control
    within := by simp only [List.length_append]; have last := later.within; omega
    grants := grants.append later.grants
    trace := by simpa only [blockObservations,List.map_append] using congrArg₂ List.append history later.trace
    exits := later.exits
    cursor := by rw [later.cursor,dest]
    memory := by simpa only [frame,dest] using later.memory
    stable := ?_ }
  intro r unchanged
  apply Eq.trans (later.stable r unchanged)
  apply keep
  intro changed
  apply unchanged
  simp only [List.mem_cons, List.not_mem_nil, or_false] at changed ⊢
  tauto

private theorem emitter_not_changed {r : Reg}
    (outside : r ∉ [5#5,6#5,7#5,10#5,12#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
    r ∉ [5#5,6#5,7#5,10#5,13#5,14#5,15#5,28#5,29#5,30#5] := by
  intro member
  apply outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
  tauto

/-- Append the actual linked index-increment and return-to-guard
instructions to a record emitter, preserving all its writes. -/
theorem EncodePiecePath.advance {c : Call} {p : Placement} {s : CPU} {bytes : ByteArray}
    {budget : Nat} {events : List MeasureEventSite}
    (piece : EncodePiecePath c p s bytes 0x138 budget events) :
    ∃ rows out, ControlPath .encode p.code.base s rows out ∧
      rows.length ≤ budget+2 ∧ AuthorizedRows c p rows ∧
      out.pc = Routine.encode.address p.code.base + 0x58#64 ∧
      out.reg 12#5 = s.reg 12#5 + 1#64 ∧
      out.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 bytes.size ∧
      EncodePieceMemory (s.reg 10#5) s.mem out.mem bytes ∧
      (∀ r : Reg, r ∉ [5#5,6#5,7#5,10#5,12#5,13#5,14#5,15#5,28#5,29#5,30#5] →
        out.reg r = s.reg r) ∧ rows = piece.rows ++ positionRows piece.final encodeRecordAdvance := by
  let out := applySites piece.final encodeRecordAdvance
  obtain ⟨endPath, finish, index, mem⟩ := encode_record_advance_control piece.final piece.exits
  have grants : AuthorizedRows c p (positionRows piece.final encodeRecordAdvance) :=
    encoder_fetch_rows piece.final _ (by decide)
  have changed : encodeRecordAdvance.all (fun row =>
      (encodeWrites row.2).all (fun r => decide (r = 12#5))) = true := by decide
  have keep (r : Reg) (apart : r ≠ 12#5) : out.reg r = piece.final.reg r := by
    apply encode_frame_rows
    intro row seen wrote
    exact apart (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp changed row seen) r wrote))
  refine ⟨_,out,piece.control.append endPath,?_,piece.grants.append grants,finish,?_,?_,?_,?_,rfl⟩
  · rw [List.length_append]
    have len : (positionRows piece.final encodeRecordAdvance).length = 2 := rfl
    have cost := piece.within
    omega
  · exact index.trans (congrArg (· + 1#64) (piece.stable 12#5 (by decide)))
  · exact (keep _ (by decide)).trans piece.cursor
  · have finalMem : out.mem = piece.final.mem := mem
    rw [finalMem]
    exact piece.memory
  · intro r held
    have stays : r ≠ 12#5 := fun old => held (by simp [old])
    apply Eq.trans (keep r stays)
    exact piece.stable r (emitter_not_changed held)

#print axioms EncodePiecePath.prepend
#print axioms EncodePiecePath.advance

end Rlp.RISCV64
