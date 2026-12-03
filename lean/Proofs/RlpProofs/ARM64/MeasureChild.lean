import RlpProofs.ARM64.Fragment
import RlpProofs.ARM64.Layout
import RlpProofs.ARM64.Overflow
import Proofs.ARM64.ImportedArithmetic

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def compareChild : Arm64.Instr :=
  .addSubShift .W64 .SUBS .xzr .x12 .x11 .LSL 0

set_option maxRecDepth 16384 in
private theorem child_test_decoded :
    imageInstruction 0x2e0 = some compareChild ∧
      imageInstruction 0x2e4 = some (.bCond .CS 0x20) := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- When the child cursor reaches the end of the list, the live comparison
exits to the header calculation. Otherwise it enters the scratch load. -/
theorem measure_child_test {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x2e0) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧
      after.status = .Running ∧ after.sp = state.sp ∧ after.regs = state.regs ∧
      after.pc = (if (state.readReg64 .x11).toNat ≤ (state.readReg64 .x12).toNat
        then base + 0x304 else base + 0x2e8) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
          (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
          trace = measureChildTestEvents base state.sp) := by
  let flags := (Arm64.AddWithCarry64 (state.readReg64 .x12) (~~~(state.readReg64 .x11)) true).2
  let compared := (state.setPState flags).advancePC
  let after := (program base).evalInst (.bCond .CS 0x20) compared
  have first : Arm64.Step (program base) state compared := by
    have actual := step_loaded (offset := 0x2e0) (by decide) child_test_decoded.1 pc loaded running
    simpa [compareChild, compared, flags, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.State.writeReg64] using actual
  have atBranch : compared.pc = base + 0x2e4 := by
    simp [compared, Arm64.State.setPState, pc, BitVec.add_assoc]
  have second := step_loaded (state := compared) (offset := 0x2e4)
    (by decide) child_test_decoded.2 atBranch (by exact loaded) (by exact running)
  have carried : compared.pstate.c =
      decide ((state.readReg64 .x11).toNat ≤ (state.readReg64 .x12).toNat) :=
    Crypto.ARM64.Imported.carry64_sub_ge _ _
  have afterRunning : after.status = .Running := by
    change (if Arm64.ConditionHolds .CS compared.pstate then compared.setPC (compared.pc + 0x20)
      else compared.advancePC).status = .Running
    split <;> exact running
  have protectedPath {P : Addr → Prop} {ret : Addr} (code : CodeProtected P base) :
      ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
        (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
        trace = measureChildTestEvents base state.sp := by
    have one := ProtectedRetirement.of_step (by decide) child_test_decoded.1 pc loaded running
      (by exact running) first (by rfl) (fetch_protected code (by decide) pc)
      (by simp [ProtectedAccesses, compareChild, dataAccesses])
    have two := ProtectedRetirement.of_step (by decide) child_test_decoded.2 atBranch
      (by exact loaded) (by exact running) afterRunning second (by rfl)
      (fetch_protected code (by decide) atBranch) (by simp [ProtectedAccesses, dataAccesses])
    refine ⟨_, .next one rfl (.next two rfl (.empty _)), rfl, ?_, ?_⟩
    · intro event member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · change [measureEvent state.pc state.sp, measureEvent compared.pc state.sp] = _
      rw [pc, atBranch]
      rfl
  refine ⟨after, .step first (.step second (.refl _)), ?_, ?_, ?_, ?_, ?_, protectedPath⟩
  all_goals
    unfold after Arm64.Program.evalInst Arm64.execInstWithSvc
    simp only [Arm64.ConditionHolds, carried, decide_eq_true_eq]
    split <;> try first | exact running | rfl
  · simp [Arm64.State.setPC, atBranch, BitVec.add_assoc]
  · simp [Arm64.State.advancePC, atBranch, BitVec.add_assoc]

private def loadChildLength : Arm64.Instr :=
  .ldr .W64 .X64 false .x14 (.RegOffset .x6 .x12 .UXTX 3)

set_option maxRecDepth 16384 in
private theorem loadChildLength_decoded : imageInstruction 0x2e8 = some loadChildLength := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- The recorded indexed load supplies the measured word at the current child
cursor to the addition, without changing memory. -/
theorem measure_child_load {base scratch : Addr} {state : Arm64.State} {cursor value : Nat}
    (pc : state.pc = base + 0x2e8) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x6 = scratch + 8) (position : state.readReg64 .x12 = BitVec.ofNat 64 cursor)
    (word : Rlp.Layout.WordAt (machineMemory state) scratch (8 + 8 * cursor) value)
    (readable : state.mem.canRead (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) 8 = true) :
    let after := (state.writeReg64 .x14 (BitVec.ofNat 64 value)).advancePC
    Arm64.Step (program base) state after ∧ after.pc = base + 0x2ec := by
  have address : state.readReg64 .x6 + (state.readReg64 .x12 <<< 3) =
      scratch + BitVec.ofNat 64 (8 + 8 * cursor) := by
    rw [table, position, BitVec.shiftLeft_eq_mul_twoPow]
    change scratch + BitVec.ofNat 64 8 + (BitVec.ofNat 64 cursor * BitVec.ofNat 64 8) = _
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm cursor]
  have actual := step_loaded (offset := 0x2e8) (by decide) loadChildLength_decoded pc loaded running
  constructor
  · simpa [loadChildLength, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg,
      address, readable, read_word_at word] using actual
  · simp [pc, BitVec.add_assoc]

set_option maxRecDepth 16384 in
private theorem child_advance_decoded :
    imageInstruction 0x2f4 = some (.addSubShift .W64 .ADD .x15 .x3 .x12 .LSL 5) ∧
    imageInstruction 0x2f8 = some (.ldr .W64 .X64 false .x15 (.Offset .x15 24)) ∧
    imageInstruction 0x2fc = some (.addSubShift .W64 .ADD .x12 .x12 .x15 .LSL 0) ∧
    imageInstruction 0x300 = some (.b (-32#64)) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
/-- Load the current child's pre-order subtree count and advance exactly that
many records before testing the enclosing list limit again. -/
theorem measure_child_advance {base items : Addr} {state : Arm64.State}
    {itemsOffset cursor count : Nat}
    (pc : state.pc = base + 0x2f4) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset)
    (position : state.readReg64 .x12 = BitVec.ofNat 64 cursor)
    (record : Rlp.Layout.WordAt (machineMemory state) items (itemsOffset + 32 * cursor + 24) count)
    (readable : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.status = .Running ∧
      after.sp = state.sp ∧ after.pc = base + 0x2e0 ∧
      after.regs = ((state.writeReg64 .x15 (BitVec.ofNat 64 count)).writeReg64 .x12
        (BitVec.ofNat 64 (cursor + count))).regs ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ lane, lane < 8 → P (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24 + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 4 ∧
          trace.flatMap (·.reads) = measureByteRange
            (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24)) 8 ∧
          (∀ event ∈ trace, event.writes = []) ∧
          trace = measureChildAdvanceEvents base state.sp
            (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24))) := by
  let indexed := (state.writeReg64 .x15 (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor))).advancePC
  let child := (indexed.writeReg64 .x15 (BitVec.ofNat 64 count)).advancePC
  let advanced := (child.writeReg64 .x12 (BitVec.ofNat 64 (cursor + count))).advancePC
  let after := advanced.setPC (base + 0x2e0)
  have address : state.readReg64 .x3 + (state.readReg64 .x12 <<< 5) =
      items + BitVec.ofNat 64 (itemsOffset + 32 * cursor) := by
    rw [table, position, BitVec.shiftLeft_eq_mul_twoPow]
    change items + BitVec.ofNat 64 itemsOffset + (BitVec.ofNat 64 cursor * BitVec.ofNat 64 32) = _
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm cursor]
  have first : Arm64.Step (program base) state indexed := by
    have actual := step_loaded (offset := 0x2f4) (by decide) child_advance_decoded.1 pc loaded running
    simpa [indexed, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, unsigned_add_result,
      address] using actual
  have indexedPC : indexed.pc = base + 0x2f8 := by simp [indexed, pc, BitVec.add_assoc]
  have indexedAddr : indexed.readReg64 .x15 + 24 = items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24) := by
    simp (config := {decide := true}) [indexed, Arm64.Reg.x15, BitVec.ofNat_add, BitVec.add_assoc]
  have hread : indexed.mem.canRead (indexed.readReg64 .x15 + 24#64) 8 = true := by
    rw [show indexed.readReg64 .x15 + 24#64 = _ from indexedAddr]
    exact readable
  have hword : indexed.mem.read64 (indexed.readReg64 .x15 + 24#64) = BitVec.ofNat 64 count := by
    rw [show indexed.readReg64 .x15 + 24#64 = _ from indexedAddr]
    exact read_word_at record
  have second : Arm64.Step (program base) indexed child := by
    have actual := step_loaded (state := indexed) (offset := 0x2f8) (by decide)
      child_advance_decoded.2.1 indexedPC (by exact loaded) (by exact running)
    simpa [child, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.Memory.readSized, Arm64.State.writeReg, hread, hword] using actual
  have childPC : child.pc = base + 0x2fc := by simp [child, indexedPC, BitVec.add_assoc]
  have third : Arm64.Step (program base) child advanced := by
    have actual := step_loaded (state := child) (offset := 0x2fc) (by decide)
      child_advance_decoded.2.2.1 childPC (by exact loaded) (by exact running)
    simpa (config := {decide := true}) [advanced, child, indexed, Arm64.Program.evalInst,
      Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x12,
      Arm64.Reg.x15, Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result,
      position, BitVec.ofNat_add] using actual
  have advancedPC : advanced.pc = base + 0x300 := by simp [advanced, childPC, BitVec.add_assoc]
  have fourth : Arm64.Step (program base) advanced after := by
    have actual := step_loaded (state := advanced) (offset := 0x300) (by decide)
      child_advance_decoded.2.2.2 advancedPC (by exact loaded) (by exact running)
    simpa [after, Arm64.Program.evalInst, Arm64.execInstWithSvc, advancedPC, BitVec.add_assoc] using actual
  refine ⟨after, .step first (.step second (.step third (.step fourth (.refl _)))),
    rfl, running, rfl, rfl, ?_, ?_⟩
  · cases state
    simp [after, advanced, child, indexed, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.RegFile.write]
    funext i
    by_cases here : i = 15#5 <;> simp [here]
  · intro P ret code grant
    have a := ProtectedRetirement.of_step (by decide) child_advance_decoded.1 pc loaded running
      (by exact running) first (by rfl) (fetch_protected code (by decide) pc)
      (by simp [ProtectedAccesses, dataAccesses])
    have b := ProtectedRetirement.of_step (by decide) child_advance_decoded.2.1 indexedPC
      (by exact loaded) (by exact running) (by exact running) second (by rfl)
      (fetch_protected code (by decide) indexedPC) (by
        simp [ProtectedAccesses, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes]
        intro lane lower
        rw [show indexed.readReg64 .x15 + 24#64 = _ from indexedAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact grant lane lower)
    have c := ProtectedRetirement.of_step (by decide) child_advance_decoded.2.2.1 childPC
      (by exact loaded) (by exact running) (by exact running) third (by rfl)
      (fetch_protected code (by decide) childPC) (by simp [ProtectedAccesses, dataAccesses])
    have d := ProtectedRetirement.of_step (by decide) child_advance_decoded.2.2.2 advancedPC
      (by exact loaded) (by exact running) (by exact running) fourth (by rfl)
      (fetch_protected code (by decide) advancedPC) (by simp [ProtectedAccesses, dataAccesses])
    refine ⟨_, .next a rfl (.next b rfl (.next c rfl (.next d rfl (.empty _)))), rfl, ?_, ?_, ?_⟩
    · change measureByteRange (indexed.readReg64 .x15 + 24) 8 ++ [] = _
      simp only [List.append_nil]
      exact congrArg (fun p => measureByteRange p 8) indexedAddr
    · intro event member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    · change [measureEvent state.pc state.sp, measureEvent indexed.pc state.sp
        (measureByteRange (indexed.readReg64 .x15 + 24) 8), measureEvent child.pc state.sp,
          measureEvent advanced.pc state.sp] = _
      rw [pc, indexedPC, childPC, advancedPC, indexedAddr]
      rfl

structure ChildRegisters (base items scratch : Addr) (itemsOffset cursor stop total : Nat)
    (state : Arm64.State) : Prop where
  pc : state.pc = base + 0x2e0
  loaded : (program base).CodeLoaded state.mem
  running : state.status = .Running
  records : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset
  scratchBase : state.readReg64 .x6 = scratch + 8
  limit : state.readReg64 .x11 = BitVec.ofNat 64 stop
  child : state.readReg64 .x12 = BitVec.ofNat 64 cursor
  sum : state.readReg64 .x13 = BitVec.ofNat 64 total

private theorem congr_gpr {first second : Arm64.State} (same : first.regs = second.regs) (r : BitVec 5) :
    first.readReg64 (.gpr r) = second.readReg64 (.gpr r) := by
  simp [Arm64.State.readReg64, same]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
/-- One non-overflowing direct-child iteration. The measured length is loaded
from scratch, added to the running total, and the cursor advances using the
subtree count loaded from the records. -/
theorem measure_child_iteration {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset cursor stop total count childLength : Nat}
    (entry : ChildRegisters base items scratch itemsOffset cursor stop total state)
    (more : cursor < stop) (stopFits : stop < 2 ^ 64)
    (sumFits : total + childLength < 2 ^ 64)
    (childCount : Rlp.Layout.WordAt (machineMemory state) items (itemsOffset + 32 * cursor + 24) count)
    (measured : Rlp.Layout.WordAt (machineMemory state) scratch (8 + 8 * cursor) childLength)
    (recordsReadable : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24)) 8 = true)
    (scratchReadable : state.mem.canRead (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      ChildRegisters base items scratch itemsOffset (cursor + count) stop (total + childLength) after ∧
      KeepsRegs measureRegs state after ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ lane, lane < 8 → P (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24 + lane))) →
        (∀ lane, lane < 8 → P (scratch + BitVec.ofNat 64 (8 + 8 * cursor + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 9 ∧
          trace.flatMap (·.reads) = measureByteRange (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) 8 ++
            measureByteRange (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24)) 8 ∧
          (∀ event ∈ trace, event.writes = []) ∧
          trace = ((measureChildTestEvents base state.sp ++
            measureChildLoadEvents base state.sp (scratch + BitVec.ofNat 64 (8 + 8 * cursor))) ++
            scalarEvents base state.sp 0x2ec 2) ++
            measureChildAdvanceEvents base state.sp (items + BitVec.ofNat 64 (itemsOffset + 32 * cursor + 24))) := by
  obtain ⟨tested, testedRun, testedMem, testedStatus, testedStack, testedRegs, testedPC, testTrace⟩ :=
    measure_child_test entry.pc entry.loaded entry.running
  have takesLoad : tested.pc = base + 0x2e8 := by
    rw [testedPC, entry.limit, entry.child, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt stopFits, Nat.mod_eq_of_lt (by omega : cursor < 2 ^ 64), if_neg (by omega)]
  let read := (tested.writeReg64 .x14 (BitVec.ofNat 64 childLength)).advancePC
  obtain ⟨loadStep, loadPC⟩ := measure_child_load takesLoad (testedMem.symm ▸ entry.loaded) testedStatus
    ((congr_gpr testedRegs 6).trans entry.scratchBase) ((congr_gpr testedRegs 12).trans entry.child)
    (by simpa [machineMemory, testedMem] using measured) (testedMem.symm ▸ scratchReadable)
  have readMem : read.mem = state.mem := testedMem
  have readRunning : read.status = .Running := testedStatus
  have oldSum : read.readReg64 .x13 = BitVec.ofNat 64 total := by
    simp (config := {decide := true}) [read, Arm64.Reg.x13, Arm64.Reg.x14]
    exact (congr_gpr testedRegs 13).trans entry.sum
  have childValue : read.readReg64 .x14 = BitVec.ofNat 64 childLength := by
    simp (config := {decide := true}) [read, Arm64.Reg.x14]
  obtain ⟨added, addedRun, addedMem, addedStatus, addedStack, addedRegs, addedPC, addTrace⟩ :=
    CarrySite.childSum.step (state := read) loadPC (readMem.symm ▸ entry.loaded) readRunning
  have noCarry : ¬2 ^ 64 ≤ (read.readReg64 .x13).toNat + (read.readReg64 .x14).toNat := by
    rw [oldSum, childValue, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : total < 2 ^ 64), Nat.mod_eq_of_lt (by omega : childLength < 2 ^ 64)]
    omega
  have takesAdvance : added.pc = base + 0x2f4 := by
    change added.pc = (if 2 ^ 64 ≤ (read.readReg64 .x13).toNat + (read.readReg64 .x14).toNat
      then base + 0x340 else base + 0x2f4) at addedPC
    rwa [if_neg noCarry] at addedPC
  have addedReadOther (r : BitVec 5) (zero : r ≠ 31#5) (notSum : r ≠ 13#5) (notLength : r ≠ 14#5) :
      added.readReg64 (.gpr r) = state.readReg64 (.gpr r) := by
    rw [congr_gpr addedRegs r]
    simp only [CarrySite.destination, CarrySite.leftRegister, CarrySite.right, Arm64.Reg.x13,
      Crypto.ARM64.Imported.reg_write_gpr, if_neg zero, if_neg (by decide : 13#5 ≠ 31#5),
      if_neg notSum]
    simp only [read, Crypto.ARM64.Imported.reg_advance, Arm64.Reg.x14,
      Crypto.ARM64.Imported.reg_write_gpr, if_neg zero, if_neg (by decide : 14#5 ≠ 31#5),
      if_neg notLength]
    exact congr_gpr testedRegs r
  have allMem := addedMem.trans readMem
  obtain ⟨after, advancedRun, advancedMem, advancedStatus, advancedStack, advancedPC, advancedRegs, advanceTrace⟩ :=
    measure_child_advance takesAdvance (allMem.symm ▸ entry.loaded) addedStatus
      ((addedReadOther 3 (by decide) (by decide) (by decide)).trans entry.records)
      ((addedReadOther 12 (by decide) (by decide) (by decide)).trans entry.child)
      (by simpa [machineMemory, allMem] using childCount) (allMem.symm ▸ recordsReadable)
  refine ⟨after, steps_then testedRun (.step loadStep (steps_then addedRun advancedRun)),
    advancedMem.trans allMem, advancedStack.trans (addedStack.trans testedStack),
    ⟨advancedPC, (advancedMem.trans allMem).symm ▸ entry.loaded, advancedStatus, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [show after.readReg64 .x3 = _ from congr_gpr advancedRegs 3]
    simpa (config := {decide := true}) [Arm64.Reg.x12, Arm64.Reg.x15] using
      (addedReadOther 3 (by decide) (by decide) (by decide)).trans entry.records
  · rw [show after.readReg64 .x6 = _ from congr_gpr advancedRegs 6]
    simpa (config := {decide := true}) [Arm64.Reg.x12, Arm64.Reg.x15] using
      (addedReadOther 6 (by decide) (by decide) (by decide)).trans entry.scratchBase
  · rw [show after.readReg64 .x11 = _ from congr_gpr advancedRegs 11]
    simpa (config := {decide := true}) [Arm64.Reg.x12, Arm64.Reg.x15] using
      (addedReadOther 11 (by decide) (by decide) (by decide)).trans entry.limit
  · rw [show after.readReg64 .x12 = _ from congr_gpr advancedRegs 12]
    simp (config := {decide := true}) [Arm64.Reg.x12]
  · rw [show after.readReg64 .x13 = _ from congr_gpr advancedRegs 13]
    simp (config := {decide := true}) only [Arm64.Reg.x12, Arm64.Reg.x15,
      Crypto.ARM64.Imported.reg_write_gpr, if_false]
    change added.readReg64 .x13 = _
    rw [show added.readReg64 .x13 = _ from congr_gpr addedRegs 13]
    simp (config := {decide := true}) only [CarrySite.destination, CarrySite.leftRegister, CarrySite.right,
      Arm64.Reg.x13, Crypto.ARM64.Imported.reg_write_gpr, if_false, if_true]
    change read.readReg64 .x13 + read.readReg64 .x14 = _
    rw [oldSum, childValue, BitVec.ofNat_add]

  · intro r kept
    rw [congr_gpr advancedRegs r]
    simp [measureRegs] at kept
    rcases kept with rfl | rfl | rfl | rfl | rfl <;>
      simpa (config := {decide := true}) [Arm64.Reg.x12, Arm64.Reg.x15] using
        addedReadOther _ (by decide) (by decide) (by decide)

  · intro P ret code recordGrant scratchGrant
    obtain ⟨test, pathTest, lenTest, testAccess, testEvents⟩ := testTrace (ret := ret) code
    obtain ⟨addition, pathAdd, lenAdd, addAccess, addedEvents⟩ := addTrace (ret := ret) code
    obtain ⟨advance, pathAdvance, lenAdvance, readsAdvance, writesAdvance, advanceEvents⟩ :=
      advanceTrace (ret := ret) code recordGrant
    have address : tested.readReg64 .x6 + (tested.readReg64 .x12 <<< 3) =
        scratch + BitVec.ofNat 64 (8 + 8 * cursor) := by
      rw [show tested.readReg64 .x6 = scratch + 8 from (congr_gpr testedRegs 6).trans entry.scratchBase,
        show tested.readReg64 .x12 = BitVec.ofNat 64 cursor from (congr_gpr testedRegs 12).trans entry.child,
        BitVec.shiftLeft_eq_mul_twoPow]
      change scratch + BitVec.ofNat 64 8 + (BitVec.ofNat 64 cursor * BitVec.ofNat 64 8) = _
      rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm cursor]
    have data : ProtectedAccesses P loadChildLength tested := by
      simp [ProtectedAccesses, loadChildLength, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
        Arm64.MemWidth.bytes, address]
      intro lane lower
      simpa [BitVec.ofNat_add, BitVec.add_assoc] using scratchGrant lane lower
    have checked := ProtectedRetirement.of_step (by decide) loadChildLength_decoded takesLoad
      (testedMem.symm ▸ entry.loaded) testedStatus readRunning loadStep (by rfl)
      (fetch_protected code (by decide) takesLoad) data
    have pathRead : ProtectedPrefix P base ret tested [observation loadChildLength tested] read :=
      .next checked rfl (.empty _)
    have readsLoad : (observation loadChildLength tested).reads =
        measureByteRange (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) 8 := by
      simp [observation, loadChildLength, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
        Arm64.MemWidth.bytes, address]
      rfl
    have noTest : test.flatMap (·.reads) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (testAccess e he).1
    have noAdd : addition.flatMap (·.reads) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (addAccess e he).1
    let trace := test ++ [observation loadChildLength tested] ++ addition ++ advance
    refine ⟨trace, ((pathTest.append pathRead).append pathAdd).append pathAdvance,
      by simp [trace, lenTest, lenAdd, lenAdvance], ?_, ?_, ?_⟩
    · simp [trace, List.flatMap_append, noTest, noAdd, readsLoad, readsAdvance]
    · intro event member
      have h : event ∈ test ∨ event = observation loadChildLength tested ∨ event ∈ addition ∨ event ∈ advance := by
        simpa [trace, List.mem_append, or_assoc] using member
      rcases h with h | rfl | h | h
      · exact (testAccess _ h).2
      · rfl
      · exact (addAccess _ h).2
      · exact writesAdvance _ h
    · have loadedEvent : observation loadChildLength tested =
          measureSiteEvent base state.sp 0x2e8 (measureByteRange (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) 8) := by
        change measureEvent tested.pc tested.sp (observation loadChildLength tested).reads = _
        rw [takesLoad, testedStack, readsLoad]
        rfl
      have keptSP : added.sp = state.sp := addedStack.trans testedStack
      have readSP : read.sp = state.sp := testedStack
      change (((test ++ [observation loadChildLength tested]) ++ addition) ++ advance) = _
      rw [testEvents, loadedEvent, addedEvents, advanceEvents, keptSP, readSP]
      rfl

end Rlp.ARM64
