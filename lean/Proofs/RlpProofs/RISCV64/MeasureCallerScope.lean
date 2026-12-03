import RlpProofs.RISCV64.MeasureReverseScope
import RlpProofs.RISCV64.MeasurePrepare
import RlpProofs.RISCV64.MeasureABI
import RlpProofs.RISCV64.ControlUnique

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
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
theorem measure_abi_operand_scope {p : Rlp.Baseline.Placement} {auth : Authority} {state : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (capacity : scratchSize rs.size ≤ scratch.bytes) :
    ∃ rows out, ControlPath .measure p.code.base state.cpu rows out ∧ out.pc = p.returnAddress ∧
      AuthorizedRows (.measure items dataRegion scratch itemsOff dataOff rs data) p rows := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have args : ItemsAt state.cpu.mem.read8 items itemsOff rs ∧ ByteListAt state.cpu.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized state.cpu.mem.read8 scratch := valid
  obtain ⟨itemsAt, dataAt, wf, scratchAt⟩ := args
  have scratchFits : scratchSize rs.size < 2^64 := Nat.lt_of_le_of_lt capacity scratchAt.2.2.2.1
  have apart := place.2.2.2.2.2.1.2
  have itemsApart : scratch.Disjoint items := apart scratch (by simp [Call.mutableRegions]) items (by simp [Call.inputs])
  have dataApart : scratch.Disjoint dataRegion := apart scratch (by simp [Call.mutableRegions]) dataRegion (by simp [Call.inputs])
  obtain ⟨table, bytes, frame⟩ := measure_args_from_layout itemsAt dataAt scratchAt.1 capacity itemsApart dataApart
  have arg0 : state.cpu.reg 10#5 = items.base := machine.registers ⟨0, by change 0 < 3; decide⟩
  have arg1 : state.cpu.reg 11#5 = dataRegion.base := machine.registers ⟨1, by change 1 < 3; decide⟩
  have arg2 : state.cpu.reg 12#5 = scratch.base := machine.registers ⟨2, by change 2 < 3; decide⟩
  have pc : state.cpu.pc = Routine.measure.address p.code.base := machine.pc
  obtain ⟨reverse, unchanged, link⟩ := measure_prepare state.cpu pc arg0 arg1 arg2
    itemsAt.1.2.2.2.2.1 itemsAt.1.2.2.2.2.2 dataAt.1.2.2.2.2.1 scratchAt.2.2.2
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1 capacity
  let start := measurePrepared state.cpu
  have startMem : start.mem = state.cpu.mem := unchanged
  have tableReady : MeasureItems start (items.base + BitVec.ofNat 64 itemsOff) rs := by
    intro j inside
    simpa only [startMem] using table j inside
  have dataReady : BytesAt start.mem.read8 (dataRegion.base + BitVec.ofNat 64 dataOff) 0 data := by
    intro lane
    simpa only [startMem] using bytes lane
  have noneYet : MeasuredSuffix start scratch.base rs data rs.size := by
    intro j unprocessed inside
    omega
  obtain ⟨beforeStatus, count, over, scopedProof, bound, _, _, stable, finish⟩ :=
    measure_reverse_scoped itemsAt dataAt rfl rfl rfl capacity scratchAt.1 scratchAt.2.1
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
  have outPC : out.pc = p.returnAddress := by
    change (measureRet.step (exit.setStatus.step beforeStatus)).pc = _
    have linkValue : (measureRet.step (exit.setStatus.step beforeStatus)).pc =
        beforeStatus.reg 1#5 &&& ~~~(1#64) := (exit.effect beforeStatus).2.1
    rw [linkValue, stable 1#5 (by decide) (by decide), link, machine.link]
    exact measure_link_mask _ machine.linkAligned
  have beforeRetPC : beforeRet.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (exit.offset + 2) := by
    change beforeStatus.pc + 2#64 = _
    rw [statusPC, BitVec.ofNat_add, BitVec.add_assoc]
  have tail : ScopedControl .measure c p beforeStatus out 2 := by
    refine ⟨_, ControlPath.cons statusPC exit.sites.1 (ControlPath.cons beforeRetPC exit.sites.2 (.nil out)), ?_, ?_⟩
    · change 2 ≤ 2
      decide
    · exact free_rows [(0,exit.setStatus),(0,measureRet)] beforeStatus (by cases over <;> decide)
  have prologue : ScopedControl .measure c p state.cpu (runMeasurePrelude state.cpu) 9 :=
    ⟨_, measure_prelude_control state.cpu pc, by change 9 ≤ 9; decide,
      measure_prelude_operands state.cpu arg0 arg1 arg2 itemsAt dataAt scratchAt⟩
  have branch := (measure_prelude_effect state.cpu
    (by simpa [arg0] using itemsAt.1.2.2.2.2.1) (by simpa [arg0] using itemsAt.1.2.2.2.2.2)
    (by simpa [arg1] using dataAt.1.2.2.2.2.1) (by simpa [arg2] using scratchAt.2.2.2)
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1).2.2.2.2.2.1
  have preparePC : (runMeasurePrelude state.cpu).pc = Routine.measure.address p.code.base + 0x18#64 := by
    rw [branch, if_neg (Nat.not_lt_of_ge capacity), pc]
  have prepare : ScopedControl .measure c p (runMeasurePrelude state.cpu) start 1 :=
    ⟨_, ControlPath.cons preparePC scratchBaseSite (.nil _), by change 1 ≤ 1; decide,
      free_rows [(0,scratchBaseOp)] (runMeasurePrelude state.cpu) (by decide)⟩
  obtain ⟨rows, shape, _, granted⟩ := ((prologue.append prepare).append scopedProof).append tail
  exact ⟨rows, out, shape, outPC, granted⟩

#print axioms measure_abi_operand_scope

end Rlp.RISCV64
