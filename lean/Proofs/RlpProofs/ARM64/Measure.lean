import RlpProofs.ARM64.MeasureEntry
import RlpProofs.ARM64.Capacity
import RlpProofs.ARM64.MeasureReturn

namespace Rlp.ARM64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (nonvolatile)
open Rlp.Layout

/-- From a portable caller entry, insufficient scratch returns the reference
status through the actual linked measure instructions. This path does not
modify any byte or the stack. -/
theorem measure_insufficient_scratch
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Rlp.Reference.Record} {bytes : ByteArray}
    {placement : Rlp.Baseline.Placement} {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) placement authority state)
    (short : scratch.bytes < Rlp.Reference.scratchSize records.size) :
    ∃ final, Arm64.Steps (program placement.code.base) state final ∧ final.status = .Running ∧
      final.pc = placement.returnAddress ∧ final.mem = state.mem ∧ final.sp = state.sp ∧
      nonvolatile final = nonvolatile state ∧
      (Call.measure items data scratch itemsOffset dataOffset records bytes).resultAt
        (machineMemory final) (final.readReg64 .x0).toNat := by
  have native := entry.2.2.2.2
  obtain ⟨_, _, _, scratchLayout⟩ := entry.2.1
  have scratchBound : scratch.bytes < 2 ^ 64 := scratchLayout.2.2.2.1
  obtain ⟨prepared, head, _, count, _, scratchReg, bound⟩ := measure_loads_of_entry entry
  obtain ⟨checked, comparison, memory, running, stack, regs, branch, _⟩ :=
    measure_capacity_check head.pc (head.memory.symm ▸ native.loaded) head.status bound
  have comparedShort :
      (prepared.readReg64 .x6).toNat < 8 + 8 * (prepared.readReg64 .x4).toNat := by
    rw [scratchReg, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt scratchBound,
      BitVec.toNat_ofNat]
    have countBound : records.size < 2 ^ 64 := by
      rw [count, BitVec.toNat_ofNat] at bound
      obtain ⟨itemsLayout, _, _, _⟩ := entry.2.1
      obtain ⟨itemsSized, _, _, itemSpan, _, _⟩ := itemsLayout.1
      have sizeLimit : items.bytes < 2 ^ 64 := itemsSized.2.2.2.1
      omega
    rw [Nat.mod_eq_of_lt countBound]
    exact short
  have exitPC : checked.pc = placement.code.base + BitVec.ofNat 64 MeasureExit.insufficientScratch.offset := by
    rw [branch, if_pos comparedShort]
    rfl
  obtain ⟨final, returned, status, returnPC, code, finalMemory, finalSP, finalRegs, _⟩ :=
    MeasureExit.insufficientScratch.returns exitPC
      ((memory.trans head.memory).symm ▸ native.loaded) running
  have link : checked.readReg64 .x30 = state.readReg64 .x30 :=
    congrFun (regs.trans head.preserved) ⟨12, by decide⟩
  refine ⟨final, steps_then head.executed (steps_then comparison returned), status,
    returnPC.trans (link.trans native.savedLink), finalMemory.trans (memory.trans head.memory),
    finalSP.trans (stack.trans head.stack), finalRegs.trans (regs.trans head.preserved), ?_⟩
  rw [code]
  simp only [Call.resultAt, Rlp.Reference.measure_short records bytes scratch.bytes short]
  rfl

set_option maxRecDepth 16384 in
/-- The reverse measure loop terminates via the live zero-count branch and
the ordinary success return. -/
theorem measure_return_when_done {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x270)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running)
    (done : state.readReg64 .x7 = 0#64) :
    ∃ final, Arm64.Steps (program base) state final ∧ final.status = .Running ∧
      final.pc = state.readReg64 .x30 ∧ final.readReg64 .x0 = 0#64 ∧
      final.mem = state.mem ∧ final.sp = state.sp ∧ nonvolatile final = nonvolatile state := by
  let atExit := state.setPC (base + 0x330)
  have decoded : imageInstruction 0x270 = some (.cbz .W64 false .x7 0xc0) := by decide +kernel
  have actual := step_loaded (offset := 0x270) (by decide) decoded pc loaded running
  have destination : state.pc + 0xc0#64 = base + 0x330 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have first : Arm64.Step (program base) state atExit := by
    simpa [atExit, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg,
      done, destination] using actual
  obtain ⟨final, rest, status, ret, code, mem, stack, kept, _⟩ :=
    MeasureExit.success.returns (state := atExit) (base := base) rfl loaded running
  exact ⟨final, .step first rest, status, by exact ret, by exact code, by exact mem,
    by exact stack, by exact kept⟩

/-- Compose verified reverse-loop iterations through the actual zero-count
branch and return. The invariant records the scratch suffix and stable entry
state, and the iteration theorem advances it one record. -/
theorem measure_loop_then_return {base : Addr} (invariant : Nat → Arm64.State → Prop)
    (ready : ∀ {n state}, invariant n state →
      state.pc = base + 0x270 ∧ (program base).CodeLoaded state.mem ∧
      state.status = .Running ∧ state.readReg64 .x7 = BitVec.ofNat 64 n)
    (iterate : ∀ {n state}, invariant (n + 1) state →
      ∃ next, Arm64.Steps (program base) state next ∧ invariant n next)
    {n : Nat} {state : Arm64.State} (begins : invariant n state) :
    ∃ done final, invariant 0 done ∧ Arm64.Steps (program base) state final ∧
      final.status = .Running ∧ final.pc = done.readReg64 .x30 ∧
      final.readReg64 .x0 = 0#64 ∧ final.mem = done.mem ∧ final.sp = done.sp ∧
      nonvolatile final = nonvolatile done := by
  induction n generalizing state with
  | zero =>
    obtain ⟨pc, loaded, running, count⟩ := ready begins
    obtain ⟨final, steps, status, ret, code, mem, stack, kept⟩ :=
      measure_return_when_done pc loaded running count
    exact ⟨state, final, begins, steps, status, ret, code, mem, stack, kept⟩
  | succ n ih =>
    obtain ⟨next, head, after⟩ := iterate begins
    obtain ⟨done, final, complete, tail, status, ret, code, mem, stack, kept⟩ := ih after
    exact ⟨done, final, complete, steps_then head tail, status, ret, code, mem, stack, kept⟩

end Rlp.ARM64
