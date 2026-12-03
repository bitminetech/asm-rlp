import RlpProofs.RISCV64.MeasurePrepare
import RlpProofs.RISCV64.MeasureReverseControl
import RlpProofs.RISCV64.MeasureLayout
import RlpProofs.WorkBound

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Rlp.Reference Rlp.Layout

/-- Architectural arguments and separated data for a nested call to the
measurement leaf. The actual link may point into another linked routine. -/
structure MeasureCallEntry (p : Rlp.Baseline.Placement) (continuation : Addr)
    (items data scratch : Region) (s : CPU) : Prop where
  itemArgument : s.reg 10#5 = items.base
  dataArgument : s.reg 11#5 = data.base
  scratchArgument : s.reg 12#5 = scratch.base
  pc : s.pc = Routine.measure.address p.code.base
  link : s.reg 1#5 = continuation
  linkAligned : continuation.toNat % 2 = 0
  itemsApart : scratch.Disjoint items
  dataApart : scratch.Disjoint data

private theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem nested_reverse_result {base items bytes scratch : Addr} {rs : Array Record} {data : ByteArray}
    {scratchCapacity : Nat} {s : CPU}
    (wf : WellFormed rs data) (fits : scratchSize rs.size < 2^64)
    (enough : scratchSize rs.size ≤ scratchCapacity)
    (entry : ReverseEntry base items bytes scratch rs.size s)
    (table : MeasureItems s items rs) (payload : BytesAt s.mem.read8 bytes 0 data)
    (frame : MeasureDataFrame items bytes scratch rs data) :
    ∃ (beforeReturn : CPU) (count : Nat) (over : Bool) (exit : MeasureExit) (out : CPU),
      ReverseMeasure base rs data s rs.size count over beforeReturn ∧
      count + 12 ≤ 2048 * (1 + rs.size) - 32 ∧
      beforeReturn.pc = Routine.measure.address base + BitVec.ofNat 64 exit.offset ∧
      Routine.measure.opAt exit.offset = some exit.setStatus ∧
      out = measureRet.step (exit.setStatus.step beforeReturn) ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧
      (∀ r ∈ fixedMeasureRegs, r ≠ 14#5 → r ≠ 10#5 → out.reg r = s.reg r) ∧
      (match rlp_measure rs data scratchCapacity with
       | .ok expected => out.reg 10#5 = 0#64 ∧
           ∀ i : Fin expected.size, WordAt out.mem.read8 scratch (8 + 8 * i.val) expected[i.val]
       | .error err => out.reg 10#5 = BitVec.ofNat 64 err.code) := by
  have empty : MeasuredSuffix s scratch rs data rs.size := by intro i ge lt; omega
  obtain ⟨beforeReturn, count, over, path, length, _, _, kept, result⟩ :=
    measure_reverse wf (Nat.le_refl _) fits entry table payload empty frame
  have total := total_child_iterations wf
  have budget : count + 12 ≤ 2048 * (1 + rs.size) - 32 := by omega
  have link : beforeReturn.reg 1#5 = s.reg 1#5 := kept 1#5 (by decide) (by decide)
  cases over with
  | true =>
    obtain ⟨pc, j, inside, tooBig, _⟩ := result
    have parent := subtree_le_root wf j inside
    change subtreeLength rs data j ≤ subtreeLength rs data 0 at parent
    have overflow : wordLimit ≤ (lengths rs data)[0]?.getD 0 := Nat.le_trans tooBig parent
    let exit := MeasureExit.lengthOverflow
    let out := measureRet.step (exit.setStatus.step beforeReturn)
    have abi := exit.effect beforeReturn
    refine ⟨beforeReturn, count, true, exit, out, path, budget, pc, exit.sites.1, rfl,
      abi.2.1.trans (congrArg (· &&& ~~~(1#64)) link), ?_, ?_⟩
    · exact fun r member index status => (abi.2.2.2 r status).trans (kept r member index)
    · rw [measure_sufficient rs data _ enough, if_pos overflow]
      exact abi.1
  | false =>
    obtain ⟨pc, stored⟩ := result
    have rootWord := stored 0 (Nat.le_refl _) wf.nonempty
    have valid : ¬ wordLimit ≤ (lengths rs data)[0]?.getD 0 := Nat.not_le_of_lt rootWord.1
    let exit := MeasureExit.success
    let out := measureRet.step (exit.setStatus.step beforeReturn)
    have abi := exit.effect beforeReturn
    refine ⟨beforeReturn, count, false, exit, out, path, budget, pc, exit.sites.1, rfl,
      abi.2.1.trans (congrArg (· &&& ~~~(1#64)) link), ?_, ?_⟩
    · exact fun r member index status => (abi.2.2.2 r status).trans (kept r member index)
    · rw [measure_sufficient rs data _ enough, if_neg valid]
      refine ⟨abi.1, fun i => ?_⟩
      have inside : i.val < rs.size := by simpa [lengths_size] using i.isLt
      have w := stored i.val (Nat.zero_le _) inside
      change WordAt out.mem.read8 scratch _ _
      rw [abi.2.2.1]
      simpa [subtreeLength, Array.getElem?_eq_getElem i.isLt] using w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem measure_call_result {p : Rlp.Baseline.Placement} {s : CPU} {continuation : Addr}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid s.mem.read8)
    (machine : MeasureCallEntry p continuation items dataRegion scratch s)
    (capacity : scratchSize rs.size ≤ scratch.bytes) :
    let start := measurePrepared s
    ∃ (beforeReturn : CPU) (count : Nat) (over : Bool) (exit : MeasureExit) (out : CPU),
      ReverseMeasure p.code.base rs data start rs.size count over beforeReturn ∧
      count + 12 ≤ 2048 * (1 + rs.size) - 32 ∧
      beforeReturn.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 exit.offset ∧
      Routine.measure.opAt exit.offset = some exit.setStatus ∧
      out = measureRet.step (exit.setStatus.step beforeReturn) ∧ out.pc = continuation ∧
      (match rlp_measure rs data scratch.bytes with
       | .ok expected => out.reg 10#5 = 0#64 ∧
           ∀ i : Fin expected.size, WordAt out.mem.read8 scratch.base (8 + 8 * i.val) expected[i.val]
       | .error err => out.reg 10#5 = BitVec.ofNat 64 err.code) := by
  have args : ItemsAt s.mem.read8 items itemsOff rs ∧ ByteListAt s.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized s.mem.read8 scratch := valid
  obtain ⟨itemsAt, dataAt, wf, scratchAt⟩ := args
  have scratchFits : scratchSize rs.size < 2^64 :=
    Nat.lt_of_le_of_lt capacity scratchAt.2.2.2.1
  have itemsApart := machine.itemsApart
  have dataApart := machine.dataApart
  obtain ⟨table, bytes, frame⟩ :=
    measure_args_from_layout itemsAt dataAt scratchAt.1 capacity itemsApart dataApart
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
  obtain ⟨beforeReturn, count, over, exit, out, ran, budget, ending, statusSite, final, pcOut, _, answer⟩ :=
    nested_reverse_result wf scratchFits capacity reverse tableReady dataReady frame
  refine ⟨beforeReturn, count, over, exit, out, ran, budget, ending, statusSite, final, ?_, answer⟩
  rw [pcOut, link, machine.link]
  exact aligned_return continuation machine.linkAligned

#print axioms measure_call_result

end Rlp.RISCV64
