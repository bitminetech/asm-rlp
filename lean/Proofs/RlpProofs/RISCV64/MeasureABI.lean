import RlpProofs.RISCV64.MeasurePrepare
import RlpProofs.RISCV64.MeasureReverseControl
import RlpProofs.RISCV64.MeasureLayout

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Rlp.Reference Rlp.Layout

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
theorem measure_abi_result {p : Rlp.Baseline.Placement} {auth : Authority} {state : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (capacity : scratchSize rs.size ≤ scratch.bytes) :
    let start := measurePrepared state.cpu
    ∃ (beforeReturn : CPU) (count : Nat) (over : Bool) (exit : MeasureExit) (out : CPU),
      ReverseMeasure p.code.base rs data start rs.size count over beforeReturn ∧
      count + 12 ≤ 2048 * (1 + rs.size) ∧
      beforeReturn.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 exit.offset ∧
      Routine.measure.opAt exit.offset = some exit.setStatus ∧
      out = measureRet.step (exit.setStatus.step beforeReturn) ∧ out.pc = p.returnAddress ∧
      (match rlp_measure rs data scratch.bytes with
       | .ok expected => out.reg 10#5 = 0#64 ∧
           ∀ i : Fin expected.size, WordAt out.mem.read8 scratch.base (8 + 8 * i.val) expected[i.val]
       | .error err => out.reg 10#5 = BitVec.ofNat 64 err.code) := by
  have args : ItemsAt state.cpu.mem.read8 items itemsOff rs ∧ ByteListAt state.cpu.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized state.cpu.mem.read8 scratch := valid
  obtain ⟨itemsAt, dataAt, wf, scratchAt⟩ := args
  have scratchFits : scratchSize rs.size < 2^64 :=
    Nat.lt_of_le_of_lt capacity scratchAt.2.2.2.1
  have apart := place.2.2.2.2.2.1.2
  have itemsApart : scratch.Disjoint items := apart scratch (by simp [Call.mutableRegions]) items (by simp [Call.inputs])
  have dataApart : scratch.Disjoint dataRegion := apart scratch (by simp [Call.mutableRegions]) dataRegion (by simp [Call.inputs])
  obtain ⟨table, bytes, frame⟩ :=
    measure_args_from_layout itemsAt dataAt scratchAt.1 capacity itemsApart dataApart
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
  obtain ⟨beforeReturn, count, over, exit, out, ran, budget, ending, statusSite, final, pcOut, _, answer⟩ :=
    measure_reverse_result wf scratchFits capacity reverse tableReady dataReady frame
  refine ⟨beforeReturn, count, over, exit, out, ran, budget, ending, statusSite, final, ?_, answer⟩
  rw [pcOut, link, machine.link]
  exact aligned_return p.returnAddress machine.linkAligned

#print axioms measure_abi_result

end Rlp.RISCV64
