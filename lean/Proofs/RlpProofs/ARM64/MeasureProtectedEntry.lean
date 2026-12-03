import RlpProofs.ARM64.MeasureTraceCapacity
import RlpProofs.ARM64.MeasureTraceCursor
import RlpProofs.ARM64.MeasureTraceEntry
import RlpProofs.ARM64.MeasureLoopEntry

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement Event)
open Crypto.Baseline (Region Authority)

/-- A sufficient scratch loan reaches the reverse loop after twelve
protected retirements with the actual linked ABI fields loaded. -/
theorem measure_protected_setup
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement}
    {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state)
    (capacity : scratchSize records.size ≤ scratch.bytes) :
    let P := p.footprint (.measure items data scratch itemsOffset dataOffset records bytes)
    ∃ initial trace, ProtectedPrefix P p.code.base p.returnAddress state trace initial ∧ trace.length = 12 ∧
      initial.pc = p.code.base + 0x270 ∧ initial.status = .Running ∧
      initial.mem = state.mem ∧ initial.sp = state.sp ∧
      initial.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset ∧
      initial.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset ∧
      initial.readReg64 .x6 = scratch.base + 8 ∧
      initial.readReg64 .x7 = BitVec.ofNat 64 records.size ∧
      initial.readReg64 .x30 = p.returnAddress ∧ records.size < wordLimit ∧
      CodeProtected P p.code.base ∧ nonvolatile initial = nonvolatile state ∧ initial.vregs = state.vregs := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  let P := p.footprint call
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨prepared, first, headPath, headCount, head, headVec, tableReg, countReg, dataReg, _,
    countNat, scratchNat, countFits, code, _, _⟩ := measure_loads_trace_of_entry entry
  obtain ⟨checked, middle, capacityPath, middleCount, memComp, liveComp, spComp, keepComp, vecComp,
    branch, _, _, retained⟩ :=
    measure_capacity_trace (ret := p.returnAddress) head.pc (head.memory.symm ▸ native.loaded)
      head.status (countNat.symm ▸ countFits) code
  have noShort : ¬scratch.bytes < 8 + 8 * records.size := Nat.not_lt_of_ge capacity
  rw [countNat, scratchNat, if_neg noShort] at branch
  have memory := memComp.trans head.memory
  obtain ⟨initial, last, init, initCount, next, memInit, active, spInit, nvInit, vecInit, initialized, _⟩ :=
    measure_initialize_trace (ret := p.returnAddress) branch (memory.symm ▸ native.loaded) liveComp code
  have wholeMem := memInit.trans memory
  have argument : state.readReg64 .x2 = scratch.base :=
    native.arguments ⟨2, by change 2 < 3; decide⟩
  have scratchPtr : checked.readReg64 .x2 = scratch.base :=
    (retained 2 (by decide)).trans (head.scratchPtr.trans argument)
  let readings := (checked.writeReg64 .x6 (checked.readReg64 .x2 + 8)).writeReg64 .x7
      (checked.readReg64 .x4)
  have read r : initial.readReg64 (.gpr r) = readings.readReg64 (.gpr r) := by
    simp only [Arm64.State.readReg64, readings, initialized]
  have initialCount : initial.readReg64 .x7 = BitVec.ofNat 64 records.size := by
    rw [show initial.readReg64 .x7 = readings.readReg64 .x7 from read 7]
    simpa (config := {decide := true}) [readings, Arm64.Reg.x7] using
      (retained 4 (by decide)).trans countReg
  have initialItems : initial.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset := by
    rw [show initial.readReg64 .x3 = readings.readReg64 .x3 from read 3]
    simpa (config := {decide := true}) [readings, Arm64.Reg.x3, Arm64.Reg.x6, Arm64.Reg.x7] using
      (retained 3 (by decide)).trans tableReg
  have initialData : initial.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset := by
    rw [show initial.readReg64 .x5 = readings.readReg64 .x5 from read 5]
    simpa (config := {decide := true}) [readings, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7] using
      (retained 5 (by decide)).trans dataReg
  have initialScratch : initial.readReg64 .x6 = scratch.base + 8 := by
    rw [show initial.readReg64 .x6 = readings.readReg64 .x6 from read 6]
    simp (config := {decide := true}) [readings, Arm64.Reg.x6, Arm64.Reg.x7, scratchPtr]
  have initialLink : initial.readReg64 .x30 = p.returnAddress := by
    rw [show initial.readReg64 .x30 = readings.readReg64 .x30 from read 30]
    have loadedLink : prepared.readReg64 .x30 = state.readReg64 .x30 :=
      congrFun head.preserved ⟨12, by decide⟩
    simpa (config := {decide := true}) [readings, Arm64.Reg.x30, Arm64.Reg.x6, Arm64.Reg.x7] using
      (retained 30 (by decide)).trans (loadedLink.trans native.savedLink)

  exact ⟨initial, (first ++ middle) ++ last, (headPath.append capacityPath).append init,
    by simp [headCount, middleCount, initCount], next, active, wholeMem,
    spInit.trans (spComp.trans head.stack), initialItems, initialData, initialScratch, initialCount,
    initialLink, by unfold wordLimit; omega, code, nvInit.trans (keepComp.trans head.preserved),
    vecInit.trans (vecComp.trans headVec)⟩

end Rlp.ARM64
