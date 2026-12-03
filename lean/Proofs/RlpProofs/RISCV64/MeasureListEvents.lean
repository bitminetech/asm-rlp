import RlpProofs.RISCV64.MeasureChildLoopEvents
import RlpProofs.RISCV64.MeasureHeaderEvents
import RlpProofs.RISCV64.MeasureListControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region Memory)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- The complete linked list body is scoped by the caller's item and scratch
    regions, including the partial scan before its first overflow. -/
theorem measure_list_events (s : CPU) {p : Rlp.Baseline.Placement}
    {itemRegion dataRegion scratchRegion : Region} {itemsOff dataOff i : Nat} {rs : Array Record} {data : ByteArray}
    {tableMemory : Memory} (table : ItemsAt tableMemory itemRegion itemsOff rs)
    (wf : WellFormed rs data) (inside : i < rs.size) (kind : (recordAt rs i).kind = .list)
    (position : s.reg 14#5 = BitVec.ofNat 64 i)
    (recordWord : WordAt s.mem.read8 (s.reg 17#5) 24 (recordAt rs i).items)
    (pc : s.pc = Routine.measure.address p.code.base + 0x6c#64)
    (itemBase : s.reg 13#5 = itemRegion.base + BitVec.ofNat 64 itemsOff)
    (recordBase : s.reg 17#5 = (itemRegion.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i))
    (scratchBase : s.reg 16#5 = scratchRegion.base + 8#64)
    (reads : ChildInputs (itemRegion.base + BitVec.ofNat 64 itemsOff) scratchRegion.base
      (i + 1) (i + (recordAt rs i).items) rs data s) (limit : rs.size < 2^64) :
    let call := Call.measure itemRegion dataRegion scratchRegion itemsOff dataOff rs data
    let expected := subtreeLength rs data i
    ∃ out budget,
      (∃ rows, ControlPath .measure p.code.base s rows out ∧
        blockObservations rows = (measureListEvents (itemRegion.base + BitVec.ofNat 64 itemsOff)
          scratchRegion.base ((itemRegion.base + BitVec.ofNat 64 itemsOff) + BitVec.ofNat 64 (32 * i))
          rs data i).map (MeasureEventSite.atBase (Routine.measure.address p.code.base))) ∧
        budget ≤ 46 + 11 * (childrenOf rs i).length ∧
      FixedMeasureRegs s out ∧ out.mem = s.mem ∧
      (if wordLimit ≤ expected then out.pc = Routine.measure.address p.code.base + 0xca#64 else
        out.pc = Routine.measure.address p.code.base + 0xb6#64 ∧ out.reg 30#5 = BitVec.ofNat 64 expected) := by
  let call := Call.measure itemRegion dataRegion scratchRegion itemsOff dataOff rs data
  let payload := childSum rs data (i + 1) (i + (recordAt rs i).items)
  have form := wf.record i inside
  have partition := form.2.2
  rw [kind] at partition
  have within := form.2.1
  have stopFits : i + (recordAt rs i).items < 2^64 := by omega
  obtain ⟨ready, mem⟩ := measure_list_setup_effect s position recordWord pc itemBase scratchBase
  have reads' : ChildInputs (itemRegion.base + BitVec.ofNat 64 itemsOff) scratchRegion.base
      (i + 1) (i + (recordAt rs i).items) rs data (runMeasureListSetup s) := by
    intro j lo hi
    simpa [mem] using reads j lo hi
  have initial := measure_list_setup_control s pc
  have initialTrace := measure_list_setup_event_blocks s pc recordBase
  obtain ⟨after, count, over, scan, ⟨childRows, children, childTrace⟩, budget, untouched, carry, computed⟩ :=
    measure_child_sum_events (dataRegion := dataRegion) (dataOff := dataOff) table rfl rfl within partition stopFits (by decide : 0 < wordLimit) ready reads'
  change count ≤ 11 * (childrenOf rs i).length + 1 at budget
  have serial := initial.append children
  have lengthEq : subtreeLength rs data i = prefixSize payload + payload := list_subtree_length inside kind
  have fixed := measure_list_fixed s after count over scan
  cases over with
  | true =>
    have big : wordLimit ≤ payload := by simpa [payload] using carry.mp rfl
    have overflow : wordLimit ≤ subtreeLength rs data i := by rw [lengthEq]; omega
    refine ⟨after, 4 + count, ⟨_, serial, ?_⟩, by omega, fixed, untouched.trans mem,
      by simpa only [if_pos overflow] using computed⟩
    have notSmall : ¬ payload < wordLimit := by omega
    unfold blockObservations at *
    simp only [List.map_append, initialTrace, childTrace, measureListEvents, show childSum rs data
      (i+1) (i+(recordAt rs i).items) = payload from rfl, if_neg notSmall, List.append_nil, List.append_assoc, childrenOf]
  | false =>
    have payloadFits : payload < wordLimit := by
      apply Nat.lt_of_not_ge
      intro big
      have impossible := carry.mpr (by simpa [payload] using big)
      cases impossible
    obtain ⟨nextPC, sum⟩ := computed
    have exactPayload : (after.reg 30#5).toNat = payload := by
      rw [sum, Nat.zero_add]
      exact Nat.mod_eq_of_lt payloadFits
    obtain ⟨headerRows, header, headerTrace⟩ := HeaderLoop.list.finish_events after nextPC
    change (after.reg 30#5).toNat = payload at exactPayload
    rw [show (after.reg HeaderLoop.list.payload).toNat = payload from exactPayload] at headerTrace
    let out := finishMeasureList after
    obtain ⟨same, length, branch⟩ := HeaderLoop.list.finish_effect after
    change out.reg 30#5 = BitVec.ofNat 64 (prefixSize (after.reg 30#5).toNat + (after.reg 30#5).toNat) at length
    change out.pc = after.pc + (if wordLimit ≤ prefixSize (after.reg 30#5).toNat + (after.reg 30#5).toNat
      then 0x30#64 else 0x1c#64) at branch
    rw [exactPayload] at length branch
    refine ⟨out, 4 + count + 30, ⟨_, serial.append header, ?_⟩, by omega, fixed,
      same.trans (untouched.trans mem), ?_⟩
    · unfold blockObservations at *
      simp only [List.map_append, initialTrace, childTrace, headerTrace, measureListEvents,
        show childSum rs data (i+1) (i+(recordAt rs i).items) = payload from rfl,
        if_pos payloadFits, List.append_assoc, childrenOf]
    rw [lengthEq]
    by_cases overflow : wordLimit ≤ prefixSize payload + payload
    · rw [if_pos overflow, branch, if_pos overflow, nextPC, BitVec.add_assoc]
      rfl
    · rw [if_neg overflow]
      refine ⟨?_, length⟩
      rw [branch, if_neg overflow, nextPC, BitVec.add_assoc]
      rfl

#print axioms measure_list_events

end Rlp.RISCV64
