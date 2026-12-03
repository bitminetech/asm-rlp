import RlpProofs.RISCV64.EncodeTraversalState
import RlpProofs.RISCV64.EncodeDispatch

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def encodeForwardTraceSites (items data scratch out : Region) (io bo : Nat) (rs : Array Record)
    (bytes : ByteArray) : List MeasureEventSite :=
  encodeTraversalTraceSites (encodeIterationTraceSites items data scratch out io bo rs bytes) 0 rs.size
    ++ encoderTerminalTraceSites

/-- The native forward loop writes the concatenation of the record
contributions at the cursor, then sets status zero at its linked exit. -/
theorem encode_forward_control {p : Placement} {s init : CPU}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (wf : WellFormed rs bytes)
    (ready : EncodeLoopState p init items data scratch out io bo rs bytes 0 s)
    (scratchValid : scratch.Valid) (scratchAligned : scratch.base.toNat % 8 = 0)
    (scratchRoom : scratchSize rs.size ≤ scratch.bytes)
    (outputValid : out.Valid)
    (fits : 24 + (wireSpan (wirePiece rs bytes) 0 rs.size).size < wordLimit)
    (room : 24 + (wireSpan (wirePiece rs bytes) 0 rs.size).size ≤ out.bytes)
    (itemsOut : out.Disjoint items) (dataOut : out.Disjoint data) (scratchOut : out.Disjoint scratch) :
    let c := Call.encode items data scratch out io bo rs bytes
    ∃ rows final, ControlPath .encode p.code.base s rows final ∧
      rows.length ≤ 3 + 130 * rs.size + 6 * rs.foldl (fun n r => if r.kind = .bytes then n + r.length else n) 0 ∧
      AuthorizedRows c p rows ∧
      final.pc = Routine.encode.address p.code.base + 0x146#64 ∧
      final.reg 10#5 = 0#64 ∧
      EncodePieceMemory (out.base + 24#64) s.mem final.mem (wireSpan (wirePiece rs bytes) 0 rs.size) ∧
      (∀ r ∈ calleeSaved, final.reg r = init.reg r) ∧
      blockObservations rows = (encodeForwardTraceSites items data scratch out io bo rs bytes).map
        (MeasureEventSite.atBase (Routine.encode.address p.code.base)) := by
  let call := Call.encode items data scratch out io bo rs bytes
  let cost := fun i => 130 + 6 * recordCopyBytes (recordAt rs i)
  have all (i : Nat) (st : CPU) (inside : i < rs.size)
      (holds : EncodeLoopState p init items data scratch out io bo rs bytes i st) :=
    encode_one_record wf inside holds scratchValid scratchAligned scratchRoom
      outputValid fits room itemsOut dataOut scratchOut
  have wholeFits : (wireSpan (wirePiece rs bytes) 0 rs.size).size < 2^64 := by
    change 24 + (wireSpan (wirePiece rs bytes) 0 rs.size).size < 2^64 at fits
    omega
  obtain ⟨rows,done,path,used,grants,last,_,memory,readTrace⟩ :=
    encode_traversal (c := call) (cost := cost) all 0 rs.size s (by omega) ready wholeFits
  have finalIndex : done.reg 12#5 = BitVec.ofNat 64 rs.size := by
    simpa only [Nat.zero_add] using last.index
  have terminal : done.reg 12#5 = done.reg 11#5 := finalIndex.trans last.count.symm
  let finished := encodeRecordGuard.step done
  obtain ⟨finishGuard,leave,same,kept⟩ := encode_record_guard_terminal done last.pc terminal
  obtain ⟨finish,shell,ok,mem⟩ := encode_record_finish_control finished leave
  let final := applySites finished encodeRecordFinish
  have grant1 : AuthorizedRows call p [(done,encodeRecordGuard)] :=
    encoder_fetch_row done encodeRecordGuard rfl
  have grant2 : AuthorizedRows call p (positionRows finished encodeRecordFinish) :=
    encoder_fetch_rows finished _ rfl
  have bound := encode_cost_bound rs cost 130 6 (fun _ _ => Nat.le_refl _)
  have none : s.reg 10#5 = out.base + 24#64 := ready.cursor
  have finalMem : final.mem = done.mem := mem.trans same
  refine ⟨_,final,path.append (finishGuard.append finish),?_,grants.append (grant1.append grant2),
    shell,ok,?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]
    have count : (positionRows finished encodeRecordFinish).length = 2 := rfl
    simp only [encodeTraversalBudget] at used
    omega
  · rw [finalMem,← none]
    exact memory
  · intro r saved
    have others : r ≠ 10#5 := by
      have check : calleeSaved.all (fun r => decide (r ≠ 10#5)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp check r saved)
    have first : final.reg r = finished.reg r := by
      apply encode_frame_rows
      have check : encodeRecordFinish.all (fun row =>
        (encodeWrites row.2).all (fun j => decide (j = 10#5))) = true := by decide
      intro row seen wrote
      exact others (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row seen) r wrote))
    exact first.trans ((kept r).trans (last.frame r saved))
  · have lastTrace := encode_terminal_trace done last.pc terminal
    simpa only [encodeForwardTraceSites,blockObservations,List.map_append,List.append_assoc] using
      congrArg₂ List.append readTrace lastTrace

#print axioms encode_forward_control

end Rlp.RISCV64
