import RlpProofs.RISCV64.MeasureNestedABI
import RlpProofs.RISCV64.MeasureReverseEvents
import RlpProofs.MeasureWrittenRange
import RlpProofs.RISCV64.MeasureEventBlocks
import RlpProofs.RISCV64.MeasurePrepare
import RlpProofs.RISCV64.MeasureABI
import RlpProofs.RISCV64.ControlUnique

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Rlp.Baseline (Event)
open Crypto.Baseline (Region Authority)
open Rlp.Reference Rlp.Layout

private theorem measure_link_mask (addr : Addr) (aligned : addr.toNat % 2 = 0) :
    addr &&& ~~~(1#64) = addr := by
  have bit : addr &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have all : (1#64 ||| ~~~(1#64)) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1#64) = (addr &&& 1#64) ||| (addr &&& ~~~(1#64)) := by rw [bit, BitVec.zero_or]
    _ = addr &&& (1#64 ||| ~~~(1#64)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [all, BitVec.and_allOnes]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- Every data operand of the sufficient-scratch path lies in an admitted
    item, byte-list or scratch region and meets its scalar alignment. -/
theorem measure_call_event_sites {p : Rlp.Baseline.Placement} {s : CPU} {continuation : Addr}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid s.mem.read8)
    (machine : MeasureCallEntry p continuation items dataRegion scratch s)
    (capacity : scratchSize rs.size ≤ scratch.bytes) :
    ∃ rows out, ControlPath .measure p.code.base s rows out ∧ out.pc = continuation ∧
      blockObservations rows = (measureCallEvents items dataRegion scratch itemsOff dataOff rs data).map
        (MeasureEventSite.atBase (Routine.measure.address p.code.base)) := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have args : ItemsAt s.mem.read8 items itemsOff rs ∧ ByteListAt s.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized s.mem.read8 scratch := valid
  obtain ⟨itemsAt, dataAt, wf, scratchAt⟩ := args
  have scratchFits : scratchSize rs.size < 2^64 := Nat.lt_of_le_of_lt capacity scratchAt.2.2.2.1
  have itemsApart := machine.itemsApart
  have dataApart := machine.dataApart
  obtain ⟨table, bytes, frame⟩ := measure_args_from_layout itemsAt dataAt scratchAt.1 capacity itemsApart dataApart
  have arg0 : s.reg 10#5 = items.base := machine.itemArgument
  have arg1 : s.reg 11#5 = dataRegion.base := machine.dataArgument
  have arg2 : s.reg 12#5 = scratch.base := machine.scratchArgument
  have pc : s.pc = Routine.measure.address p.code.base := machine.pc
  obtain ⟨reverse, unchanged, link⟩ := measure_prepare s pc arg0 arg1 arg2
    itemsAt.1.2.2.2.2.1 itemsAt.1.2.2.2.2.2 dataAt.1.2.2.2.2.1 scratchAt.2.2.2
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1 capacity
  let start := measurePrepared s
  have startMem : start.mem = s.mem := unchanged
  have tableReady : MeasureItems start (items.base + BitVec.ofNat 64 itemsOff) rs := by
    intro j inside
    simpa only [startMem] using table j inside
  have dataReady : BytesAt start.mem.read8 (dataRegion.base + BitVec.ofNat 64 dataOff) 0 data := by
    intro lane
    simpa only [startMem] using bytes lane
  have noneYet : MeasuredSuffix start scratch.base rs data rs.size := by
    intro j unprocessed inside
    omega
  let preludeRows := positionRows s measurePrelude
  let baseRows := positionRows (runMeasurePrelude s) [(0, scratchBaseOp)]
  let initialRows := preludeRows ++ baseRows
  obtain ⟨beforeStatus, bodyRows, count, over, bodyPath, bodyEvents, bound, _, _, stable, exitClass, finish⟩ :=
    measure_reverse_events itemsAt dataAt rfl rfl rfl
      wf (Nat.le_refl _) scratchFits reverse tableReady dataReady noneYet frame
  have statusPC :
      beforeStatus.pc = Routine.measure.address p.code.base +
        BitVec.ofNat 64 (if over then MeasureExit.lengthOverflow else MeasureExit.success).offset := by
    cases over
    · exact finish.1
    · exact finish.1
  let exit := if over then MeasureExit.lengthOverflow else MeasureExit.success
  let beforeRet := exit.setStatus.step beforeStatus
  let out := measureRet.step beforeRet
  have outPC : out.pc = continuation := by
    change (measureRet.step (exit.setStatus.step beforeStatus)).pc = _
    have linkValue : (measureRet.step (exit.setStatus.step beforeStatus)).pc =
        beforeStatus.reg 1#5 &&& ~~~(1#64) := (exit.effect beforeStatus).2.1
    rw [linkValue, stable 1#5 (by decide) (by decide), link, machine.link]
    exact measure_link_mask _ machine.linkAligned
  have beforeRetPC : beforeRet.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (exit.offset + 2) := by
    change beforeStatus.pc + 2#64 = _
    rw [statusPC, BitVec.ofNat_add, BitVec.add_assoc]
  let tailRows := positionRows beforeStatus [(0,exit.setStatus),(0,measureRet)]
  have tailPath : ControlPath .measure p.code.base beforeStatus tailRows out :=
    .cons statusPC exit.sites.1 (.cons beforeRetPC exit.sites.2 (.nil out))
  have exitEvents := measure_exit_event_blocks exit beforeStatus statusPC
  have prologue : ControlPath .measure p.code.base s preludeRows (runMeasurePrelude s) :=
    measure_prelude_control s pc
  have branch := (measure_prelude_effect s
    (by simpa [arg0] using itemsAt.1.2.2.2.2.1) (by simpa [arg0] using itemsAt.1.2.2.2.2.2)
    (by simpa [arg1] using dataAt.1.2.2.2.2.1) (by simpa [arg2] using scratchAt.2.2.2)
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1).2.2.2.2.2.1
  have preparePC : (runMeasurePrelude s).pc = Routine.measure.address p.code.base + 0x18#64 := by
    rw [branch, if_neg (Nat.not_lt_of_ge capacity), pc]
  have prepare : ControlPath .measure p.code.base (runMeasurePrelude s) baseRows start :=
    .cons preparePC scratchBaseSite (.nil _)
  have firstTrace := measure_prelude_event_blocks s pc arg0 arg1 arg2
  have baseTrace : blockObservations baseRows =
      (bareSites [0x18]).map (MeasureEventSite.atBase (Routine.measure.address p.code.base)) := by
    simp [baseRows, blockObservations, positionRows, stripEvent, observation, scratchBaseOp,
      bareSites, MeasureEventSite.atBase, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, preparePC]
  have exitEq : exit = if measureStoreCutoff rs data rs.size = 0 then MeasureExit.success else .lengthOverflow := by
    cases over with
    | false => exact (if_pos (exitClass.mp rfl)).symm
    | true =>
      have notZero : measureStoreCutoff rs data rs.size ≠ 0 := by
        intro z
        cases exitClass.mpr z
      exact (if_neg notZero).symm
  refine ⟨initialRows ++ (bodyRows ++ tailRows), out,
    (prologue.append prepare).append (bodyPath.append tailPath), outPC, ?_⟩
  change blockObservations preludeRows = _ at firstTrace
  change blockObservations tailRows = _ at exitEvents
  unfold blockObservations at *
  simp only [initialRows, List.map_append, firstTrace, baseTrace, bodyEvents, exitEvents]
  rw [measureCallEvents, if_neg (Nat.not_lt_of_ge capacity), ← exitEq]
  simp only [List.map_append, List.append_assoc]

#print axioms measure_call_event_sites

end Rlp.RISCV64
