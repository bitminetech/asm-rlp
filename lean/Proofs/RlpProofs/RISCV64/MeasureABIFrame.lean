import RlpProofs.RISCV64.MeasureABI
import RlpProofs.RISCV64.MeasureReverseFrame

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region Authority)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- The complete linked instruction sequence before the final RET, with the
    documented output words and the bound on retired scalar instructions. -/
theorem measure_abi_trace_frame {p : Rlp.Baseline.Placement} {auth : Authority} {state : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (capacity : scratchSize rs.size ≤ scratch.bytes) :
    ∃ (rows : List (CPU × Op)) (beforeReturn : CPU) (exit : MeasureExit) (out : CPU),
      ControlPath .measure p.code.base state.cpu rows beforeReturn ∧
      rows.length + 1 ≤ 2048 * (1 + rs.size) ∧
      beforeReturn.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (exit.offset + 2) ∧
      out = measureRet.step beforeReturn ∧ out.pc = p.returnAddress ∧
      (∀ q, (∀ i < rs.size, 8 ≤ (q - cellAt scratch.base i).toNat) →
        out.mem.cells q = state.cpu.mem.cells q) ∧
      (match rlp_measure rs data scratch.bytes with
       | .ok expected => out.reg 10#5 = 0#64 ∧
           ∀ i : Fin expected.size, WordAt out.mem.read8 scratch.base (8 + 8 * i.val) expected[i.val]
       | .error err => out.reg 10#5 = BitVec.ofNat 64 err.code) := by
  obtain ⟨beforeStatus, count, over, exit, out, core, budget, statusPC, statusSite, final, atCaller, answer⟩ :=
    measure_abi_result valid place machine capacity
  have args : ItemsAt state.cpu.mem.read8 items itemsOff rs ∧ ByteListAt state.cpu.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized state.cpu.mem.read8 scratch := valid
  have permits : scratch.bytes < 2^64 := args.2.2.2.2.2.2.1
  have limit : rs.size < 2^64 := by unfold scratchSize at capacity; omega
  obtain ⟨steps, path, size⟩ := core.control limit
  have pc : state.cpu.pc = Routine.measure.address p.code.base := machine.pc
  have head := measure_prelude_control state.cpu pc
  have arg0 : state.cpu.reg 10#5 = items.base := machine.registers ⟨0, by change 0 < 3; decide⟩
  have arg1 : state.cpu.reg 11#5 = dataRegion.base := machine.registers ⟨1, by change 1 < 3; decide⟩
  have arg2 : state.cpu.reg 12#5 = scratch.base := machine.registers ⟨2, by change 2 < 3; decide⟩
  obtain ⟨itemsAt, dataAt, _, scratchAt⟩ := args
  have headFacts := measure_prelude_effect state.cpu
    (by simpa [arg0] using itemsAt.1.2.2.2.2.1) (by simpa [arg0] using itemsAt.1.2.2.2.2.2)
    (by simpa [arg1] using dataAt.1.2.2.2.2.1) (by simpa [arg2] using scratchAt.2.2.2)
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1
  have prior : (runMeasurePrelude state.cpu).pc = Routine.measure.address p.code.base + 0x18#64 := by
    have branch : (runMeasurePrelude state.cpu).pc = _ := headFacts.2.2.2.2.2.1
    rw [branch, if_neg (Nat.not_lt_of_ge capacity), pc]
  obtain ⟨entryReady, originalMem, _⟩ := measure_prepare state.cpu pc arg0 arg1 arg2
    itemsAt.1.2.2.2.2.1 itemsAt.1.2.2.2.2.2 dataAt.1.2.2.2.2.1 scratchAt.2.2.2
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1 capacity
  have setup : ControlPath .measure p.code.base (runMeasurePrelude state.cpu)
      [(runMeasurePrelude state.cpu, scratchBaseOp)] (measurePrepared state.cpu) :=
    .cons prior scratchBaseSite (.nil _)
  let beforeRet := exit.setStatus.step beforeStatus
  have trail : ControlPath .measure p.code.base beforeStatus [(beforeStatus, exit.setStatus)] beforeRet :=
    .cons statusPC statusSite (.nil _)
  have trace := ((head.append setup).append path).append trail
  have near : beforeRet.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (exit.offset + 2) := by
    change beforeStatus.pc + 2#64 = _
    rw [statusPC, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨_, beforeRet, exit, out, trace, ?_, near, final, atCaller, ?_, answer⟩
  · repeat rw [List.length_append]
    change 9 + 1 + steps.length + 1 + 1 ≤ _
    omega
  · intro q untouched
    rw [final, (exit.effect beforeStatus).2.2.1]
    exact (core.outside limit entryReady.scratch q untouched).trans (congrArg (fun m => m.cells q) originalMem)

#print axioms measure_abi_trace_frame

end Rlp.RISCV64
