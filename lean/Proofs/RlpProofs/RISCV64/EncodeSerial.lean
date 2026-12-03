import RlpProofs.RISCV64.EncodeBodyResult
import RlpProofs.RISCV64.EncodeClose
import RlpProofs.RISCV64.EncodeMeasureBudget
import RlpProofs.RISCV64.EncodeNative
import RlpProofs.RISCV64.EncodeScratchHistory

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region Authority)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

structure EncodeSerialTraceWitness {p : Placement} {s : CPU}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (path : EncodeSerial p (.encode items data scratch out io bo rs bytes) s) : Prop where
  start : path.startRows = positionRows s encodeFrameEnter
  restore : path.restoreRows = positionRows path.beforeRestore encodeFrameExitPrefix
  pop : path.beforeReturn = beforeEncodeReturn path.beforeRestore
  measureSP : path.beforeMeasure.reg 2#5 = p.stack.base
  bodySP : path.afterMeasure.reg 2#5 = p.stack.base
  restoreSP : path.beforeRestore.reg 2#5 = p.stack.base
  measureEvents : blockObservations path.measureRows =
    (measureCallEvents items data scratch io bo rs bytes).map
      (MeasureEventSite.atBase (Routine.measure.address p.code.base))
  bodyEvents : blockObservations path.bodyRows =
    (encodeBodyTraceSites items data scratch out io bo rs bytes).map
      (MeasureEventSite.atBase (Routine.encode.address p.code.base))
  measureHistory : ∀ written, ReadsAfterWrites (.encode items data scratch out io bo rs bytes) p written
    (path.measureRows.map fun row => observation row.2 row.1)
  scratchHistory : ∀ computed, rlp_measure rs bytes scratch.bytes = .ok computed →
    ∀ a, writtenSlotRange scratch.base 0 rs.size a → ∀ prior,
      a ∈ (path.measureRows.map fun row => observation row.2 row.1).foldl
        (fun w event => event.writes ++ w) prior

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

theorem encode_serial {p : Placement} {auth : Authority} {state : State}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (valid : (Call.encode items data scratch out io bo rs bytes).valid state.cpu.mem.read8)
    (placed : p.valid (.encode items data scratch out io bo rs bytes) auth)
    (entry : Entry (.encode items data scratch out io bo rs bytes) p auth state)
    (stackBytes : p.stack.bytes = 48) :
    let call := Call.encode items data scratch out io bo rs bytes
    ∃ path : EncodeSerial p call state.cpu,
      EncodeSerialTraceWitness path ∧
      call.resultAt path.final.mem.read8 (path.final.reg 10#5).toNat ∧
      (∀ r ∈ calleeSaved, path.final.reg r = state.cpu.reg r) ∧
      (∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬out.Contains a →
        path.final.mem.cells a = state.cpu.mem.cells a) ∧
      (∀ a, scratch.Contains a →
        ¬writtenSlotRange scratch.base (measureCallCutoff rs bytes scratch.bytes) rs.size a →
        path.final.mem.cells a = state.cpu.mem.cells a) ∧
      MeasuredSuffix path.final scratch.base rs bytes (measureCallCutoff rs bytes scratch.bytes) ∧
      (∀ err, rlp_encode rs bytes scratch.bytes out.bytes = .error err →
        ∀ a, out.Contains a → path.final.mem.cells a = state.cpu.mem.cells a) ∧
      (∀ payload, rlp_encode rs bytes scratch.bytes out.bytes = .ok payload →
        ∀ a, out.Contains a → (∀ j < 16, a ≠ out.base + BitVec.ofNat 64 (8 + j)) →
          (∀ j < payload.size, a ≠ out.base + 24#64 + BitVec.ofNat 64 j) →
          path.final.mem.cells a = state.cpu.mem.cells a) := by
  let call := Call.encode items data scratch out io bo rs bytes
  obtain ⟨measured⟩ := encode_measured_prefix valid placed entry stackBytes
  have wf : WellFormed rs bytes := valid.1.2.2.1
  have scratchAt : Sized state.cpu.mem.read8 scratch := valid.1.2.2.2
  obtain ⟨body⟩ := encode_body_result measured placed wf scratchAt.1 scratchAt.2.1
  let endState := body.final
  let final := applySites endState encodeFrameExit
  obtain ⟨restore,ret,closing⟩ := encode_restore_control endState body.exits
  have sp : endState.reg 2#5 = p.stack.base := (body.callee 2#5 (by decide) (by decide)).trans measured.sp
  have disjoint := placed.2.2.2.2.2.1
  have stackOutput : p.stack.Disjoint out := (List.pairwise_cons.mp disjoint.1).1 out (by simp [call,Call.mutableRegions])
  have stackScratch : p.stack.Disjoint scratch := (List.pairwise_cons.mp disjoint.1).1 scratch (by simp [call,Call.mutableRegions])
  have scratchOutput : scratch.Disjoint out :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp disjoint.1).2).1 out (by simp)
  have protectedStack (a : Addr) (inside : p.stack.Contains a) :
      endState.mem.cells a = measured.computed.mem.cells a :=
    body.frame a (fun output => stackOutput a ⟨inside,output⟩)
  have keptRegs (r : Reg) (callee : r ∈ calleeSaved)
      (untouched : r ∉ [1#5,2#5,9#5,18#5,19#5,20#5]) :
      endState.reg r = measured.computed.reg r := by
    apply body.callee r callee
    intro items
    apply untouched
    exact List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ items))
  obtain ⟨back,mem,status,restored⟩ :=
    encode_restore_wrapper entry measured body.exits placed.2.1 sp stackBytes protectedStack keptRegs
  obtain ⟨frame,aligned⟩ := encode_frame_base entry stackBytes
  have nestedCount := encode_measure_budget measured wf
  have budget : (positionRows state.cpu encodeFrameEnter).length + measured.rows.length +
      body.rows.length + (positionRows endState encodeFrameExitPrefix).length + 1 ≤ call.instructionBound := by
    have enterCount : (positionRows state.cpu encodeFrameEnter).length = 11 := rfl
    have exitCount : (positionRows endState encodeFrameExitPrefix).length = 6 := rfl
    have bodyCount := body.work
    change _ ≤ 2048 * (1 + rs.size +
      rs.foldl (fun n r => if r.kind = .bytes then n + r.length else n) 0)
    omega
  let path : EncodeSerial p call state.cpu := {
    beforeMeasure := measured.entered
    afterMeasure := measured.computed
    beforeRestore := endState
    beforeReturn := beforeEncodeReturn endState
    final := final
    startRows := positionRows state.cpu encodeFrameEnter
    measureRows := measured.rows
    bodyRows := body.rows
    restoreRows := positionRows endState encodeFrameExitPrefix
    startPath := measured.enterPath
    measurePath := measured.measurePath
    bodyPath := body.control
    restorePath := restore
    startGrant := encode_frame_enter_operands _ placed.2.1 aligned stackBytes frame
    measureGrant := measured.authorized
    bodyGrant := body.grants
    restoreGrant := encode_frame_exit_operands _ placed.2.1 aligned stackBytes sp
    reachedMeasure := measured.enteredAt
    reachedContinuation := measured.continued
    reachedRestore := body.exits
    returnsAt := ret
    actualReturn := closing.symm
    exits := back
    work := budget }
  have measureSP : measured.entered.reg 2#5 = p.stack.base :=
    ((measured.measurePath.measure_saved (r := 2#5) (by decide)).symm.trans measured.sp)
  have traced : EncodeSerialTraceWitness path :=
    ⟨rfl,rfl,rfl,measureSP,measured.sp,sp,measured.observed,body.observed,measured.history,
      fun computed success a held prior => measured.scratch_history wf success held prior⟩
  refine ⟨path,traced,?_,restored,?_,?_,?_,?_,?_⟩
  · change call.resultAt final.mem.read8 (final.reg 10#5).toNat
    rw [mem,status]
    exact body.result
  · intro a outsideStack outsideScratch outsideOut
    change final.mem.cells a = _
    rw [mem,body.frame a outsideOut]
    exact measured.callerFrame a outsideStack (fun wrote =>
      outsideScratch (encode_written_scratch_byte scratchAt.1 wrote))
  · intro a inside unwritten
    change final.mem.cells a = _
    rw [mem,body.frame a (fun output => scratchOutput a ⟨inside,output⟩)]
    exact measured.callerFrame a (fun stacked => stackScratch a ⟨stacked,inside⟩) unwritten
  · intro i lower upper
    obtain ⟨fit,word⟩ := measured.words i lower upper
    refine ⟨fit,fun lane => ?_⟩
    let a := scratch.base + BitVec.ofNat 64 (8 + 8 * i + lane.val)
    have inside : writtenSlotRange scratch.base (measureCallCutoff rs bytes scratch.bytes) rs.size a :=
      ⟨i,lower,upper,lane.val,lane.isLt,rfl⟩
    have laneIn : scratch.Contains a := encode_written_scratch_byte scratchAt.1 inside
    have remains : final.mem.cells a = measured.computed.mem.cells a := by
      rw [mem]
      exact body.frame a (fun output => scratchOutput a ⟨laneIn,output⟩)
    exact (Crypto.ARM64.Imported.read8_of_cell _ remains).trans (word lane)
  · intro err error a inside
    change final.mem.cells a = _
    rw [mem,body.unchanged err error]
    exact measured.callerFrame a (fun stack => stackOutput a ⟨stack,inside⟩) (fun written =>
      scratchOutput a ⟨encode_written_scratch_byte scratchAt.1 written,inside⟩)
  · intro payload success a inside notHeader notPayload
    change final.mem.cells a = _
    rw [mem,body.precise payload success a notHeader notPayload]
    exact measured.callerFrame a (fun stack => stackOutput a ⟨stack,inside⟩) (fun written =>
      scratchOutput a ⟨encode_written_scratch_byte scratchAt.1 written,inside⟩)

#print axioms encode_serial

end Rlp.RISCV64
