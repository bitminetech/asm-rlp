import RlpProofs.ARM64.MeasureTraceEntry
import RlpProofs.ARM64.MeasureTraceCapacity
import RlpProofs.ARM64.MeasureTraceReturn

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event Placement)
open Crypto.Baseline (Region Authority Preserves)

def shortMeasureEvents (base sp items data scratch : Addr) : List Event :=
  (measureEntryEvents base sp items data scratch ++
    [measureEvent (base + 0x258) sp, measureEvent (base + 0x25c) sp,
     measureEvent (base + 0x260) sp, measureEvent (base + 0x264) sp]) ++
    measureReturnEvents base sp .insufficientScratch

/-- A refused scratch loan retires twelve instructions, with no data stores.
The protected path runs unchanged under any schedule preserving the loans. -/
theorem measure_short_scheduled
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State} {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) p authority state)
    (short : scratch.bytes < scratchSize records.size)
    (preserves : Preserves (p.footprint (.measure items data scratch itemsOffset dataOffset records bytes)) external) :
    let call := Call.measure items data scratch itemsOffset dataOffset records bytes
    ∃ final trace, target.run p authority external call.instructionBound state = some (final, trace) ∧
      trace.length = 12 ∧ (∀ event ∈ trace, event.writes = []) ∧ returned p state final ∧
      call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
      (∀ addr, p.footprint call addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      trace = shortMeasureEvents p.code.base state.sp items.base data.base scratch.base ∧
      (external = (fun _ m => m) → final.mem = state.mem) := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  let P := p.footprint call
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨s, first, loadPath, loadLen, loaded, vec, _, _, _, _, countNat, scratchNat, countFits,
    borrowedCode, loads, loadEvents⟩ := measure_loads_trace_of_entry entry
  obtain ⟨checked, middle, capacityPath, capacityLen, same, active, stack, saved, vectors, next, accesses, capacityEvents, _⟩ :=
    measure_capacity_trace (ret := p.returnAddress) loaded.pc (loaded.memory.symm ▸ native.loaded)
      loaded.status (countNat.symm ▸ countFits) borrowedCode
  have pc : checked.pc = p.code.base + BitVec.ofNat 64 MeasureExit.insufficientScratch.offset := by
    rw [next, countNat, scratchNat, if_pos (show scratch.bytes < 8 + 8 * records.size from short)]
    rfl
  have linked : checked.readReg64 .x30 = p.returnAddress :=
    (congrFun (saved.trans loaded.preserved) ⟨12, by decide⟩).trans native.savedLink
  obtain ⟨serial, last, exit⟩ := measure_return_trace .insufficientScratch pc
    ((same.trans loaded.memory).symm ▸ native.loaded) active borrowedCode
  let trace := (first ++ middle) ++ last
  have path : ProtectedPath P p.code.base p.returnAddress state trace serial :=
    (loadPath.append capacityPath).close (linked ▸ exit.path)
  have length : trace.length = 12 := by simp [trace, loadLen, capacityLen, exit.steps]
  have budget : trace.length ≤ call.instructionBound := by
    rw [length]
    change 12 ≤ 2048 * (1 + records.size)
    omega
  obtain ⟨final, scheduled, cpu, cells⟩ :=
    path.scheduled preserves 0 call.instructionBound budget state rfl (fun _ _ => rfl)
  have status : final.status = .Running := (congrArg Arm64.State.status cpu).symm.trans exit.running
  have returnAddress : final.pc = p.returnAddress :=
    (congrArg Arm64.State.pc cpu).symm.trans (exit.pc.trans linked)
  have finalSP : final.sp = state.sp :=
    (congrArg Arm64.State.sp cpu).symm.trans (exit.stack.trans (stack.trans loaded.stack))
  have finalNV : nonvolatile final = nonvolatile state := by
    have keep : nonvolatile final = nonvolatile serial := (congrArg nonvolatile cpu).symm
    exact keep.trans (exit.saved.trans (saved.trans loaded.preserved))
  have finalVector : final.vregs = state.vregs :=
    (congrArg Arm64.State.vregs cpu).symm.trans (exit.vectors.trans (vectors.trans vec))
  have returnCode : final.readReg64 .x0 = 1#64 :=
    (congrArg (·.readReg64 .x0) cpu).symm.trans exit.code
  refine ⟨final, trace, scheduled, length, ?_, ⟨status, returnAddress, finalSP, finalNV, finalVector⟩, ?_, ?_, ?_, ?_⟩
  · intro event member
    rcases List.mem_append.mp member with earlier | lastMem
    · rcases List.mem_append.mp earlier with start | inCapacity
      · exact (loads event start).1
      · exact (accesses event inCapacity).2
    · exact exit.writes event lastMem
  · rw [returnCode]
    simp only [call, Call.resultAt, measure_short records bytes scratch.bytes short]
    rfl
  · intro addr inside
    have equal : serial.mem.read8 addr = final.mem.read8 addr := by
      simp only [Arm64.Memory.read8, cells addr inside]
    rw [← equal]
    rw [exit.memory, same, loaded.memory]
  · simp only [trace, shortMeasureEvents, loadEvents, capacityEvents, exit.observations]
    rw [stack.trans loaded.stack, loaded.stack]
  · intro identity
    rw [identity] at scheduled
    have expected := path.identity 0 call.instructionBound budget
    have sameState : final = serial := congrArg Prod.fst (Option.some.inj (scheduled.symm.trans expected))
    rw [sameState, exit.memory, same, loaded.memory]

/-- On short scratch, any independently scheduled pair preserves every
initial caller-provided scratch byte. -/
theorem measure_short_public_output
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {left right : ByteArray} {p : Placement} {authority : Authority}
    {s t : Arm64.State} {ex ey : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (leftEntry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records left) p authority s)
    (rightEntry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records right) p authority t)
    (short : scratch.bytes < scratchSize records.size)
    (keepLeft : Preserves (p.footprint (.measure items data scratch itemsOffset dataOffset records left)) ex)
    (keepRight : Preserves (p.footprint (.measure items data scratch itemsOffset dataOffset records right)) ey)
    {x y : Arm64.State} {traceX traceY : List Event}
    (runX : target.run p authority ex (Call.measure items data scratch itemsOffset dataOffset records left).instructionBound s
      = some (x, traceX))
    (runY : target.run p authority ey (Call.measure items data scratch itemsOffset dataOffset records right).instructionBound t
      = some (y, traceY)) :
    ∀ addr, scratch.Contains addr → s.mem.read8 addr = t.mem.read8 addr →
      x.mem.read8 addr = y.mem.read8 addr := by
  obtain ⟨x', a, lhs, _, _, _, _, sameX, _, _⟩ := measure_short_scheduled leftEntry short keepLeft
  obtain ⟨y', b, rhs, _, _, _, _, sameY, _, _⟩ := measure_short_scheduled rightEntry short keepRight
  have xeq : x = x' := congrArg Prod.fst (Option.some.inj (runX.symm.trans lhs))
  have yeq : y = y' := congrArg Prod.fst (Option.some.inj (runY.symm.trans rhs))
  subst x'
  subst y'
  intro addr inside eq
  have inLeft : p.footprint (.measure items data scratch itemsOffset dataOffset records left) addr :=
    ⟨scratch, by simp [Call.inputs, Call.mutableRegions], inside⟩
  have inRight : p.footprint (.measure items data scratch itemsOffset dataOffset records right) addr :=
    ⟨scratch, by simp [Call.inputs, Call.mutableRegions], inside⟩
  exact (sameX addr inLeft).trans (eq.trans (sameY addr inRight).symm)

/-- Short-scratch executions have the same observation and status on any
two authorized schedules for the same public call. -/
theorem measure_short_public_trace
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {left right : ByteArray} {p : Placement} {authority : Authority}
    {s t : Arm64.State} {ex ey : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (leftEntry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records left) p authority s)
    (rightEntry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records right) p authority t)
    (short : scratch.bytes < scratchSize records.size)
    (keepLeft : Preserves (p.footprint (.measure items data scratch itemsOffset dataOffset records left)) ex)
    (keepRight : Preserves (p.footprint (.measure items data scratch itemsOffset dataOffset records right)) ey)
    {x y : Arm64.State} {traceX traceY : List Event}
    (runX : target.run p authority ex (Call.measure items data scratch itemsOffset dataOffset records left).instructionBound s
      = some (x, traceX))
    (runY : target.run p authority ey (Call.measure items data scratch itemsOffset dataOffset records right).instructionBound t
      = some (y, traceY)) :
    traceX = traceY ∧ (x.readReg64 .x0).toNat = (y.readReg64 .x0).toNat := by
  obtain ⟨x', a, lhs, _, _, _, resultX, _, traceA, _⟩ := measure_short_scheduled leftEntry short keepLeft
  obtain ⟨y', b, rhs, _, _, _, resultY, _, traceB, _⟩ := measure_short_scheduled rightEntry short keepRight
  have eqX : (x, traceX) = (x', a) := Option.some.inj (runX.symm.trans lhs)
  have eqY : (y, traceY) = (y', b) := Option.some.inj (runY.symm.trans rhs)
  cases eqX
  cases eqY
  have nX : NativeEntry (.measure items data scratch itemsOffset dataOffset records left) p authority s :=
    leftEntry.2.2.2.2
  have nY : NativeEntry (.measure items data scratch itemsOffset dataOffset records right) p authority t :=
    rightEntry.2.2.2.2
  refine ⟨?_, ?_⟩
  · rw [traceA, traceB, nX.stackTop, nY.stackTop]
  · simp only [Call.resultAt, measure_short records left scratch.bytes short] at resultX
    simp only [Call.resultAt, measure_short records right scratch.bytes short] at resultY
    exact resultX.trans resultY.symm

end Rlp.ARM64
