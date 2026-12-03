import RlpProofs.RISCV64.EncodeGate
import RlpProofs.RISCV64.EncodeForwardControl
import RlpProofs.RISCV64.EncodeForwardResult
import RlpProofs.RISCV64.EncodeSuccessfulStart

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region Authority)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def encodeBodyTraceSites (items data scratch out : Region) (io bo : Nat)
    (rs : Array Record) (bytes : ByteArray) : List MeasureEventSite :=
  encodeGateTraceSites scratch out rs bytes ++
    match rlp_encode rs bytes scratch.bytes out.bytes with
    | .error _ => []
    | .ok _ => encoderSetupTraceSites items.base data.base out.base ++
      encodeForwardTraceSites items data scratch out io bo rs bytes

structure EncodeBodyResult (p : Placement) (items data scratch out : Region) (io bo : Nat)
    (rs : Array Record) (bytes : ByteArray) (s : CPU) where
  final : CPU
  rows : List (CPU × Op)
  control : ControlPath .encode p.code.base s rows final
  work : rows.length ≤ 24 + 130 * rs.size + 6 * rs.foldl (fun n r => if r.kind = .bytes then n + r.length else n) 0
  grants : AuthorizedRows (.encode items data scratch out io bo rs bytes) p rows
  observed : blockObservations rows = (encodeBodyTraceSites items data scratch out io bo rs bytes).map
    (MeasureEventSite.atBase (Routine.encode.address p.code.base))
  exits : final.pc = Routine.encode.address p.code.base + 0x146#64
  result : (Call.encode items data scratch out io bo rs bytes).resultAt final.mem.read8 (final.reg 10#5).toNat
  frame : ∀ a, ¬out.Contains a → final.mem.cells a = s.mem.cells a
  unchanged : ∀ err, rlp_encode rs bytes scratch.bytes out.bytes = .error err →
    final.mem = s.mem
  precise : ∀ payload, rlp_encode rs bytes scratch.bytes out.bytes = .ok payload →
    ∀ a, (∀ j < 16, a ≠ out.base + BitVec.ofNat 64 (8 + j)) →
      (∀ j < payload.size, a ≠ out.base + 24#64 + BitVec.ofNat 64 j) → final.mem.cells a = s.mem.cells a
  callee : ∀ r ∈ calleeSaved, r ∉ [9#5,18#5,19#5] → final.reg r = s.reg r

theorem encode_body_result {p : Placement} {initial : CPU} {authority : Authority}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (measured : EncodeMeasured p initial items data scratch out io bo rs bytes)
    (placed : p.valid (.encode items data scratch out io bo rs bytes) authority)
    (wellFormed : WellFormed rs bytes) (scratchValid : scratch.Valid) (scratchAligned : scratch.base.toNat % 8 = 0) :
    Nonempty (EncodeBodyResult p items data scratch out io bo rs bytes measured.computed) := by
  let c := Call.encode items data scratch out io bo rs bytes
  let s := measured.computed
  obtain ⟨gate⟩ := encode_gate measured wellFormed scratchValid scratchAligned
  have finalShape := gate.next
  have calleeGuard (r : Reg) (saved : r ∈ calleeSaved) : gate.state.reg r = s.reg r := by
    apply gate.regs
    have frame : calleeSaved.all (fun j => decide (j ∉ [5#5,6#5,7#5,10#5])) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp frame r saved)
  cases evaluated : rlp_encode rs bytes scratch.bytes out.bytes with
  | error err =>
    rw [evaluated] at finalShape
    have ret : c.resultAt gate.state.mem.read8 (gate.state.reg 10#5).toNat := by
      simp only [c,Call.resultAt,evaluated]
      change (gate.state.reg 10#5).toNat = err.code
      rw [finalShape.2]
      cases err <;> decide
    refine ⟨{
      final := gate.state
      rows := gate.rows
      control := gate.control
      work := by have used := gate.work; omega
      grants := gate.grants
      observed := by simpa only [encodeBodyTraceSites,evaluated,List.append_nil] using gate.observed
      exits := finalShape.1
      result := ret
      frame := fun a _ => congrArg (fun m => m.cells a) gate.frame
      unchanged := fun _ _ => gate.frame
      precise := ?_
      callee := fun r saved _ => calleeGuard r saved }⟩
    intro payload impossible
    rw [evaluated] at impossible
    cases impossible
  | ok expected =>
    rw [evaluated] at finalShape
    obtain ⟨ready,rootValue,offset,fits,room,space,measures⟩ := finalShape
    obtain ⟨exactWire,size⟩ := encode_stream wellFormed scratch.bytes out.bytes space fits room
    have encodeExact : expected = wireSpan (wirePiece rs bytes) 0 rs.size :=
      Except.ok.inj (evaluated.symm.trans exactWire)
    let root := subtreeLength rs bytes 0
    have psize := placed.2.2.2.2.2.1
    have outputScratch : out.Disjoint scratch := fun addr held =>
      (List.pairwise_cons.mp (List.pairwise_cons.mp psize.1).2).1 out (by simp) addr ⟨held.2,held.1⟩
    have outputItems : out.Disjoint items :=
      psize.2 out (by simp [c,Call.mutableRegions]) items (by simp [c,Call.inputs])
    have outputData : out.Disjoint data :=
      psize.2 out (by simp [c,Call.mutableRegions]) data (by simp [c,Call.inputs])
    have outPtr : gate.state.reg 20#5 = out.base := (calleeGuard _ (by decide)).trans measured.outPtr
    have sPtr : gate.state.reg 19#5 = scratch.base := (calleeGuard _ (by decide)).trans measured.scratchPtr
    have iPtr : gate.state.reg 9#5 = items.base := (calleeGuard _ (by decide)).trans measured.itemsPtr
    have dPtr : gate.state.reg 18#5 = data.base := (calleeGuard _ (by decide)).trans measured.dataPtr
    have allWords : MeasuredSuffix gate.state scratch.base rs bytes 0 := fun i _ hi => measures i hi
    have table : ItemsAt gate.state.mem.read8 items io rs := by rw [gate.frame]; exact measured.itemsAt
    have dataPlaced : ByteListAt gate.state.mem.read8 data bo bytes := by rw [gate.frame]; exact measured.dataAt
    have outSize : Sized gate.state.mem.read8 out := by rw [gate.frame]; exact measured.outputAt
    obtain ⟨beginRows,beginPath,begins,begScope,setupTrace,start,part,_,afterHeader,headerFrame,fixed⟩ :=
      encode_start_forward gate.state ready offset rootValue outPtr sPtr iPtr dPtr scratchValid space
        table dataPlaced allWords outSize (by omega) room outputItems outputData outputScratch
    obtain ⟨endRows,final,run,used,allowed,finish,status,written,kept,payloadTrace⟩ :=
      encode_forward_control wellFormed start scratchValid scratchAligned space outSize.1
        (by rw [size]; exact fits) (by rw [size]; exact room) outputItems outputData outputScratch
    have header : Part (applySites (applySites gate.state encodeOutputHeader) encodePrepareRecords).mem.read8
        out 24 (wireSpan (wirePiece rs bytes) 0 rs.size).size 1 := by
      rw [size]
      exact part
    have result := encode_forward_payload_layout written header
    have outputFrame := encode_forward_preserves_outside written outSize.1 (by rw [size]; exact room)
    have fullScope := gate.grants.append (begScope.append allowed)
    have work : (gate.rows ++ (beginRows ++ endRows)).length ≤
        24 + 130 * rs.size + 6 * rs.foldl (fun n r => if r.kind = .bytes then n + r.length else n) 0 := by
      simp only [List.length_append]
      have top := gate.work
      omega
    have ret : c.resultAt final.mem.read8 (final.reg 10#5).toNat := by
      simp only [c,Call.resultAt,evaluated]
      change (final.reg 10#5).toNat = 0 ∧ ByteListAt final.mem.read8 out 24 expected
      rw [status,encodeExact]
      exact ⟨rfl,result⟩
    refine ⟨{
      final := final
      rows := gate.rows ++ (beginRows ++ endRows)
      control := gate.control.append (beginPath.append run)
      work := work
      grants := fullScope
      observed := by
        simpa only [encodeBodyTraceSites,evaluated,blockObservations,List.map_append] using
          congrArg₂ List.append gate.observed (congrArg₂ List.append setupTrace payloadTrace)
      exits := finish
      result := ret
      frame := fun a outside => (outputFrame a outside).trans ((afterHeader a outside).trans
        (congrArg (fun m => m.cells a) gate.frame))
      unchanged := ?_
      precise := ?_
      callee := fun r saved held => (kept r saved).trans ((fixed r saved held).trans (calleeGuard r saved)) }⟩
    · intro err impossible
      rw [evaluated] at impossible
      cases impossible
    · intro payload confirmed a noHeader noPayload
      have exactArray : payload = wireSpan (wirePiece rs bytes) 0 rs.size :=
        Except.ok.inj (confirmed.symm.trans exactWire)
      rw [exactArray] at noPayload
      exact (written.preserves a noPayload).trans ((headerFrame a noHeader).trans
        (congrArg (fun m => m.cells a) gate.frame))

#print axioms encode_body_result

end Rlp.RISCV64
