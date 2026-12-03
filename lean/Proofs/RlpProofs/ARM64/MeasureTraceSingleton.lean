import RlpProofs.ARM64.MeasureTraceModel
import Proofs.ARM64.ImportedArithmetic

namespace Rlp.ARM64

open Crypto.ARM64.Imported

def singletonEndpoint (base : Addr) (state : Arm64.State) : Arm64.State :=
  let byte := state.mem.read8 (state.readReg64 .x5 + state.readReg64 .x10)
  let fetched := (state.writeReg64 .x12 (byte.zeroExtend 64)).advancePC
  let flags := (Arm64.AddWithCarry64 (byte.zeroExtend 64) (~~~128#64) true).2
  let tested := (fetched.setPState flags).advancePC
  if byte.toNat < 128 then
    ((tested.advancePC.writeReg64 .x13 1).advancePC).setPC (base + 0x328)
  else tested.setPC (tested.pc + 0xc)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
/-- The only measure instruction that reads a payload byte emits one read
at the leaf's public address. Its test selects three or five retirements
according to the public below-0x80 class. -/
theorem measure_singleton_trace {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x294) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (readable : state.mem.canRead (state.readReg64 .x5 + state.readReg64 .x10) 1 = true)
    (payloadGrant : P (state.readReg64 .x5 + state.readReg64 .x10)) :
    let small := (state.mem.read8 (state.readReg64 .x5 + state.readReg64 .x10)).toNat < 128
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧
      trace.length = (if small then 5 else 3) ∧
      after.pc = (if small then base + 0x328 else base + 0x2a8) ∧
      after.mem = state.mem ∧ after.sp = state.sp ∧ after.status = .Running ∧
      trace.flatMap (·.reads) = [state.readReg64 .x5 + state.readReg64 .x10] ∧
      (∀ e ∈ trace, e.writes = [] ∧ e.timingInputs = []) ∧
      after = singletonEndpoint base state ∧
      trace = measureSingletonEvents base state.sp (state.readReg64 .x5 + state.readReg64 .x10)
        (decide small) := by
  let byte := state.mem.read8 (state.readReg64 .x5 + state.readReg64 .x10)
  let fetched := (state.writeReg64 .x12 (byte.zeroExtend 64)).advancePC
  let flags := (Arm64.AddWithCarry64 (byte.zeroExtend 64) (~~~128#64) true).2
  let tested := (fetched.setPState flags).advancePC
  have first : Arm64.Step (program base) state fetched := by
    have decode : imageInstruction 0x294 = some (.ldr .W32 .B8 false .x12 (.RegOffset .x5 .x10 .UXTX 0)) := by
      decide +kernel
    have actual := step_loaded (offset := 0x294) (by decide) decode pc loaded running
    simpa [fetched, byte, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg32,
      BitVec.truncate_eq_setWidth, readable] using actual
  have fetchedPC : fetched.pc = base + 0x298 := by simp [fetched, pc, BitVec.add_assoc]
  have fetchedByte : fetched.readReg64 .x12 = byte.zeroExtend 64 := by
    simp (config := {decide := true}) [fetched, Arm64.Reg.x12]
  have second : Arm64.Step (program base) fetched tested := by
    have decode : imageInstruction 0x298 = some (.addSubImm .W64 .SUBS .xzr .x12 128 false) := by decide +kernel
    have actual := step_loaded (offset := 0x298) (by decide) decode fetchedPC loaded running
    simpa [tested, flags, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, fetchedByte] using actual
  have testedPC : tested.pc = base + 0x29c := by simp [tested, Arm64.State.setPState, fetchedPC, BitVec.add_assoc]
  have cond : Arm64.ConditionHolds .CS tested.pstate = decide (128 ≤ byte.toNat) := by
    change flags.c = _
    unfold flags
    rw [carry64_sub_ge]
    rfl
  have decode : imageInstruction 0x29c = some (.bCond .CS 0xc) := by decide +kernel
  have branch := step_loaded (offset := 0x29c) (by decide) decode testedPC (by exact loaded) (by exact running)
  change Arm64.Step (program base) tested (if Arm64.ConditionHolds .CS tested.pstate
    then tested.setPC (tested.pc + 0xc) else tested.advancePC) at branch
  rw [cond] at branch
  let loadInst : Arm64.Instr := .ldr .W32 .B8 false .x12 (.RegOffset .x5 .x10 .UXTX 0)
  let compareInst : Arm64.Instr := .addSubImm .W64 .SUBS .xzr .x12 128 false
  let branchInst : Arm64.Instr := .bCond .CS 0xc
  have loadProtected : ProtectedAccesses P loadInst state := by
    simp [ProtectedAccesses, loadInst, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.MemWidth.bytes]
    exact payloadGrant
  have checkedLoad := ProtectedRetirement.of_step (by decide)
    (by decide +kernel : imageInstruction 0x294 = some loadInst)
    pc loaded running (by exact running) first (by rfl) (fetch_protected code (by decide) pc) loadProtected
  have checkedCompare := ProtectedRetirement.of_step (by decide)
    (by decide +kernel : imageInstruction 0x298 = some compareInst)
    fetchedPC (by exact loaded) (by exact running) (by exact running) second (by rfl)
    (fetch_protected code (by decide) fetchedPC) (by simp [ProtectedAccesses, dataAccesses, compareInst])
  have checkBranch {selected : Arm64.State}
      (follows : Arm64.Step (program base) tested selected) (live : selected.status = .Running) :
      ProtectedRetirement P base tested branchInst selected :=
    ProtectedRetirement.of_step (by decide) (by decide +kernel) testedPC (by exact loaded)
      (by exact running) live follows (by rfl) (fetch_protected code (by decide) testedPC)
      (by simp [ProtectedAccesses, dataAccesses, branchInst])
  have payloadReads : (observation loadInst state).reads = [state.readReg64 .x5 + state.readReg64 .x10] := by
    simp [observation, loadInst, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes]
    change (List.range 1).map (fun lane => state.readReg64 .x5 + state.readReg64 .x10 +
      BitVec.ofNat 64 lane) = _
    change [state.readReg64 .x5 + state.readReg64 .x10 + 0] = _
    simp
  by_cases small : byte.toNat < 128
  · let selected := tested.advancePC
    have notLarge : ¬128 ≤ byte.toNat := by omega
    simp only [decide_eq_true_eq, if_neg notLarge] at branch
    have selectedPC : selected.pc = base + 0x2a0 := by simp [selected, testedPC, BitVec.add_assoc]
    let one := (selected.writeReg64 .x13 1).advancePC
    have move : Arm64.Step (program base) selected one := by
      have instruction : imageInstruction 0x2a0 = some (.moveWide .W64 .MOVZ .x13 1 0) := by decide +kernel
      have actual := step_loaded (offset := 0x2a0) (by decide) instruction selectedPC (by exact loaded) (by exact running)
      simpa [one, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg] using actual
    have ready : one.pc = base + 0x2a4 := by simp [one, selectedPC, BitVec.add_assoc]
    let after := one.setPC (base + 0x328)
    have jump : Arm64.Step (program base) one after := by
      have instruction : imageInstruction 0x2a4 = some (.b 0x84) := by decide +kernel
      have actual := step_loaded (offset := 0x2a4) (by decide) instruction ready (by exact loaded) (by exact running)
      simpa [after, Arm64.Program.evalInst, Arm64.execInstWithSvc, ready, BitVec.add_assoc] using actual

    let setOne : Arm64.Instr := .moveWide .W64 .MOVZ .x13 1 0
    let jumpStore : Arm64.Instr := .b 0x84
    have checkedMove := ProtectedRetirement.of_step (by decide)
      (by decide +kernel : imageInstruction 0x2a0 = some setOne)
      selectedPC (by exact loaded) (by exact running) (by exact running) move (by rfl)
      (fetch_protected code (by decide) selectedPC) (by simp [ProtectedAccesses, setOne, dataAccesses])
    have checkedJump := ProtectedRetirement.of_step (by decide)
      (by decide +kernel : imageInstruction 0x2a4 = some jumpStore)
      ready (by exact loaded) (by exact running) (by exact running) jump (by rfl)
      (fetch_protected code (by decide) ready) (by simp [ProtectedAccesses, jumpStore, dataAccesses])
    refine ⟨after, _, .next checkedLoad rfl (.next checkedCompare rfl
      (.next (checkBranch branch running) rfl
        (.next checkedMove rfl (.next checkedJump rfl (.empty _))))), ?_, ?_, rfl, rfl, running, ?_, ?_, ?_, ?_⟩
    · change 5 = (if byte.toNat < 128 then 5 else 3)
      rw [if_pos small]
    · change after.pc = (if byte.toNat < 128 then base + 0x328 else base + 0x2a8)
      rw [if_pos small]
      rfl
    · change (observation loadInst state).reads ++ [] = _
      simp [payloadReads]
    · intro e member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · unfold singletonEndpoint
      rw [if_pos (show (state.mem.read8 _).toNat < 128 from small)]
    · change [observation loadInst state, measureEvent fetched.pc state.sp, measureEvent tested.pc state.sp,
        measureEvent selected.pc state.sp, measureEvent one.pc state.sp] =
        measureSingletonEvents base state.sp (state.readReg64 .x5 + state.readReg64 .x10) (decide (byte.toNat < 128))
      have firstEvent : observation loadInst state =
          measureEvent state.pc state.sp [state.readReg64 .x5 + state.readReg64 .x10] := by
        unfold observation
        change { measureEvent state.pc state.sp with reads := (observation loadInst state).reads } = _
        rw [payloadReads]
        rfl
      rw [firstEvent, pc, fetchedPC, testedPC, selectedPC, ready, decide_eq_true small]
      rfl
  · have large : 128 ≤ byte.toNat := by omega
    simp only [decide_eq_true_eq, if_pos large] at branch
    let after := tested.setPC (tested.pc + 0xc)
    refine ⟨after, _, .next checkedLoad rfl (.next checkedCompare rfl
      (.next (checkBranch branch running) rfl (.empty _))), ?_, ?_, rfl, rfl, running, ?_, ?_, ?_, ?_⟩
    · change 3 = (if byte.toNat < 128 then 5 else 3)
      rw [if_neg small]
    · change tested.pc + 0xc = (if byte.toNat < 128 then base + 0x328 else base + 0x2a8)
      rw [testedPC, BitVec.add_assoc, if_neg small]
      rfl
    · change (observation loadInst state).reads ++ [] = _
      simp [payloadReads]
    · intro e member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · unfold singletonEndpoint
      rw [if_neg (show ¬ (state.mem.read8 _).toNat < 128 from small)]
    · change [observation loadInst state, measureEvent fetched.pc state.sp, measureEvent tested.pc state.sp] =
        measureSingletonEvents base state.sp (state.readReg64 .x5 + state.readReg64 .x10) (decide (byte.toNat < 128))
      have firstEvent : observation loadInst state =
          measureEvent state.pc state.sp [state.readReg64 .x5 + state.readReg64 .x10] := by
        unfold observation
        change { measureEvent state.pc state.sp with reads := (observation loadInst state).reads } = _
        rw [payloadReads]
        rfl
      rw [firstEvent, pc, fetchedPC, testedPC, decide_eq_false small]
      rfl

end Rlp.ARM64
