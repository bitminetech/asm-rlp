import RlpProofs.RISCV64.MeasureNestedABI
import RlpProofs.RISCV64.MeasureEventBlocks
import RlpProofs.RISCV64.CompleteSail
import RlpProofs.RISCV64.MeasureOperands
import RlpProofs.RISCV64.MeasureNative
import RlpProofs.RISCV64.MeasureHeaderScope
import RlpProofs.RISCV64.ControlEffects
import RlpProofs.RISCV64.MeasureStack
import RlpProofs.RISCV64.MeasurePreludeEligible
import RlpProofs.RISCV64.MeasureEligibleFree

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Memory Preserves Region)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event Placement)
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
/-- The linked nested capacity refusal returns to the entered continuation.
All eleven architectural observations are exact and it makes no stores. -/
theorem measure_call_short {p : Placement} {s : CPU} {continuation : Addr}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid s.mem.read8)
    (machine : MeasureCallEntry p continuation items dataRegion scratch s)
    (capacity : scratch.bytes < scratchSize rs.size) :
    let call := Call.measure items dataRegion scratch itemsOff dataOff rs data
    ∃ rows out, ControlPath .measure p.code.base s rows out ∧ rows.length = 11 ∧
      out.pc = continuation ∧ out.reg 10#5 = 1#64 ∧ out.mem = s.mem ∧
      AuthorizedRows call p rows ∧
      ReadsAfterWrites call p [] (rows.map fun row => observation row.2 row.1) ∧
      blockObservations rows = (measureCallEvents items dataRegion scratch itemsOff dataOff rs data).map
        (MeasureEventSite.atBase (Routine.measure.address p.code.base)) := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have args : ItemsAt s.mem.read8 items itemsOff rs ∧ ByteListAt s.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized s.mem.read8 scratch := valid
  obtain ⟨itemsAt, dataAt, wf, scratchAt⟩ := args
  have arg0 : s.reg 10#5 = items.base := machine.itemArgument
  have arg1 : s.reg 11#5 = dataRegion.base := machine.dataArgument
  have arg2 : s.reg 12#5 = scratch.base := machine.scratchArgument
  have pc : s.pc = Routine.measure.address p.code.base := machine.pc
  let prelude := runMeasurePrelude s
  let exit := MeasureExit.capacity
  let beforeRet := exit.setStatus.step prelude
  let out := measureRet.step beforeRet
  have fields := measure_prelude_effect s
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
  have p0 := measure_prelude_control s pc
  have p1 : ControlPath .measure p.code.base prelude [(prelude, exit.setStatus)] beforeRet :=
    .cons atStatus exit.sites.1 (.nil _)
  let rows := positionRows s measurePrelude ++ [(prelude, exit.setStatus)]
  have path : ControlPath .measure p.code.base s rows beforeRet := p0.append p1
  have beforeLink : prelude.reg 1#5 = s.reg 1#5 := by
    apply measure_frame_rows
    have stable : measurePrelude.all (fun row => decide (1#5 ∉ measureWrites row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp stable row member)
  have effect := exit.effect prelude
  have returns : out.pc = continuation := by
    have published : out.pc = prelude.reg 1#5 &&& ~~~(1#64) := effect.2.1
    rw [published, beforeLink, machine.link]
    exact maskEven _ machine.linkAligned
  have noWrites : out.mem = s.mem := effect.2.2.1.trans fields.2.2.2.2.2.2
  have headScope : AuthorizedRows c p (positionRows s measurePrelude) :=
    measure_prelude_operands s arg0 arg1 arg2 itemsAt dataAt scratchAt
  have autor : AuthorizedRows c p rows :=
    headScope.append (free_rows [(0, exit.setStatus)] prelude (by decide))
  have complete : ControlPath .measure p.code.base s (rows ++ [(beforeRet, measureRet)]) out :=
    path.append (.cons atRet exit.sites.2 (.nil _))
  have covered : AuthorizedRows c p (rows ++ [(beforeRet, measureRet)]) := by
    apply autor.append
    intro row seen access accessed
    obtain rfl := List.mem_singleton.mp seen
    change access ∈ [Access.fetch beforeRet.pc 2] at accessed
    obtain rfl := List.mem_singleton.mp accessed
    exact True.intro
  refine ⟨rows ++ [(beforeRet, measureRet)], out, complete, rfl, returns, effect.1, noWrites, covered, ?_, ?_⟩
  · have eligibility : EligibleRows c p (fun _ => False) (rows ++ [(beforeRet, measureRet)]) := by
      have first : EligibleRows c p (fun _ => False) (positionRows s measurePrelude) :=
        measure_prelude_eligible s arg0 arg1 arg2 itemsAt dataAt scratchAt
      have last : EligibleRows c p (fun _ => False) [(beforeRet, measureRet)] := by
        exact eligible_free_rows [(0, measureRet)] beforeRet (by decide)
      exact (first.append (eligible_free_rows [(0, exit.setStatus)] prelude (by decide))).append last
    exact eligibility.read_history (written := []) (fun _ h => h.elim)
  · have prologue := measure_prelude_event_blocks s pc arg0 arg1 arg2
    have tail := measure_exit_event_blocks exit prelude atStatus
    unfold blockObservations at *
    change (positionRows s measurePrelude).map (fun row => stripEvent (observation row.2 row.1)) ++
      (positionRows prelude [(0,exit.setStatus),(0,measureRet)]).map (fun row => stripEvent (observation row.2 row.1)) = _
    rw [prologue, tail]
    simp only [measureCallEvents, if_pos capacity, List.map_append]
    rfl


#print axioms measure_call_short

end Rlp.RISCV64
