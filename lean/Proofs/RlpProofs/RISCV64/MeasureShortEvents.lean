import RlpProofs.RISCV64.CompleteSail
import RlpProofs.RISCV64.MeasureOperands
import RlpProofs.RISCV64.MeasureNative
import RlpProofs.RISCV64.MeasureHeaderScope
import RlpProofs.RISCV64.ControlEffects
import RlpProofs.RISCV64.MeasureStack
import RlpProofs.RISCV64.MeasurePreludeEligible
import RlpProofs.RISCV64.MeasureEligibleFree
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Memory Preserves Region)
open Rlp.Reference Rlp.Layout
open Crypto.ARM64.Imported (read8_of_cell)

private theorem maskEven (addr : Addr) (aligned : addr.toNat % 2 = 0) :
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
/-- The insufficient-scratch check executes on Sail for every admitted ABI
    measure call with too little scratch, under arbitrary writes outside its
    borrowed regions. The eleven instructions make no stores. -/
theorem measure_native_short_events {p : Rlp.Baseline.Placement} {auth : Authority} {state : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (capacity : scratch.bytes < scratchSize rs.size)
    {advance : Nat → Memory → Memory}
    (preserves : Preserves (p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data)) advance) :
    ∃ out trace, target.run p auth advance (2048 * (1 + rs.size)) state = some (out, trace) ∧
      trace.map stripEvent = (measureCallEvents items dataRegion scratch itemsOff dataOff rs data).map
        (MeasureEventSite.atBase (Routine.measure.address p.code.base)) ∧
      (∀ e ∈ trace, e.sp = state.cpu.reg 2#5) := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have args : ItemsAt state.cpu.mem.read8 items itemsOff rs ∧ ByteListAt state.cpu.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized state.cpu.mem.read8 scratch := valid
  obtain ⟨itemsAt, dataAt, wf, scratchAt⟩ := args
  have arg0 : state.cpu.reg 10#5 = items.base := machine.registers ⟨0, by change 0 < 3; decide⟩
  have arg1 : state.cpu.reg 11#5 = dataRegion.base := machine.registers ⟨1, by change 1 < 3; decide⟩
  have arg2 : state.cpu.reg 12#5 = scratch.base := machine.registers ⟨2, by change 2 < 3; decide⟩
  have pc : state.cpu.pc = Routine.measure.address p.code.base := machine.pc
  let prelude := runMeasurePrelude state.cpu
  let exit := MeasureExit.capacity
  let beforeRet := exit.setStatus.step prelude
  let out := measureRet.step beforeRet
  have fields := measure_prelude_effect state.cpu
    (by simpa [arg0] using itemsAt.1.2.2.2.2.1) (by simpa [arg0] using itemsAt.1.2.2.2.2.2)
    (by simpa [arg1] using dataAt.1.2.2.2.2.1) (by simpa [arg2] using scratchAt.2.2.2)
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1
  have atStatus : prelude.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 exit.offset := by
    have branch : prelude.pc = _ := fields.2.2.2.2.2.1
    rw [branch, if_pos capacity, pc]
    rfl
  have atRet : beforeRet.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (exit.offset + 2) := by
    change prelude.pc + 2#64 = _
    rw [atStatus, BitVec.ofNat_add, BitVec.add_assoc]
  have p0 := measure_prelude_control state.cpu pc
  have p1 : ControlPath .measure p.code.base prelude [(prelude, exit.setStatus)] beforeRet :=
    .cons atStatus exit.sites.1 (.nil _)
  let rows := positionRows state.cpu measurePrelude ++ [(prelude, exit.setStatus)]
  have path : ControlPath .measure p.code.base state.cpu rows beforeRet := p0.append p1
  have beforeLink : prelude.reg 1#5 = state.cpu.reg 1#5 := by
    apply measure_frame_rows
    have stable : measurePrelude.all (fun row => decide (1#5 ∉ measureWrites row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp stable row member)
  have effect := exit.effect prelude
  have returns : out.pc = p.returnAddress := by
    have published : out.pc = prelude.reg 1#5 &&& ~~~(1#64) := effect.2.1
    rw [published, beforeLink, machine.link]
    exact maskEven _ machine.linkAligned
  have noWrites : out.mem = state.cpu.mem := effect.2.2.1.trans fields.2.2.2.2.2.2
  have headScope : AuthorizedRows c p (positionRows state.cpu measurePrelude) :=
    measure_prelude_operands state.cpu arg0 arg1 arg2 itemsAt dataAt scratchAt
  have autor : AuthorizedRows c p rows :=
    headScope.append (free_rows [(0, exit.setStatus)] prelude (by decide))
  have perms := machine.data_grants place path autor
  have fuel : rows.length + 1 ≤ 2048 * (1 + rs.size) := by
    change 11 ≤ 2048 * (1 + rs.size)
    omega
  obtain ⟨final, ran, related, matched⟩ :=
    path.runArchSail machine exit.sites.2 atRet place.2.2.2.1 rfl returns perms preserves fuel
  have complete : ControlPath .measure p.code.base state.cpu (rows ++ [(beforeRet, measureRet)]) out :=
    path.append (.cons atRet exit.sites.2 (.nil _))
  refine ⟨final, _, ran, ?_, ?_⟩
  · have prologue := measure_prelude_event_blocks state.cpu pc arg0 arg1 arg2
    have tail := measure_exit_event_blocks exit prelude atStatus
    unfold blockObservations at *
    simp only [measureCallEvents, if_pos capacity, List.map_append, prologue]
    change (positionRows state.cpu measurePrelude).map (fun row => stripEvent (observation row.2 row.1)) ++
      (positionRows prelude [(0,exit.setStatus),(0,measureRet)]).map (fun row => stripEvent (observation row.2 row.1)) = _
    rw [prologue, tail]
  · simpa only [List.map_append, List.map_cons, List.map_nil] using complete.measure_observed_sp

#print axioms measure_native_short_events

end Rlp.RISCV64
