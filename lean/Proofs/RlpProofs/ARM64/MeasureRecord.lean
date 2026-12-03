import RlpProofs.ARM64.MeasureEntry
import RlpProofs.ARM64.MeasureTraceModel
import Proofs.ARM64.ImportedArithmetic

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

private def kindWord (kind : Kind) : Nat :=
  if kind = .bytes then 1 else 2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- The reverse loop cursor visits the preceding ABI record and dispatches
using its live kind. The kind and offset come from the two lanes of LDP. -/
theorem measure_record_dispatch {base items : Addr} {state : Arm64.State}
    {itemsOffset index : Nat} {record : Record}
    (pc : state.pc = base + 0x270) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset)
    (cursor : state.readReg64 .x7 = BitVec.ofNat 64 (index + 1))
    (indexFits : index + 1 < wordLimit)
    (recordAt : RecordAt (machineMemory state) items (itemsOffset + 32 * index) record)
    (readKind : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index)) 8 = true)
    (readOffset : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 8)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧
      after.pc = (if record.kind = .bytes then base + 0x288 else base + 0x2d0) ∧
      after.readReg64 .x3 = state.readReg64 .x3 ∧ after.readReg64 .x5 = state.readReg64 .x5 ∧
      after.readReg64 .x6 = state.readReg64 .x6 ∧ after.readReg64 .x7 = BitVec.ofNat 64 index ∧
      after.readReg64 .x8 = items + BitVec.ofNat 64 (itemsOffset + 32 * index) ∧
      after.readReg64 .x10 = BitVec.ofNat 64 record.offset ∧
      after.readReg64 .x30 = state.readReg64 .x30 ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ lane, lane < 16 → P (items + BitVec.ofNat 64 (itemsOffset + 32 * index + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 6 ∧
          (∀ event ∈ trace, event.writes = []) ∧
          (∀ event ∈ trace, ∀ address ∈ event.reads,
            ∃ lane, lane < 16 ∧ address = items + BitVec.ofNat 64 (itemsOffset + 32 * index + lane)) ∧
          trace = measureDispatchEvents base state.sp (items + BitVec.ofNat 64 (itemsOffset + 32 * index))) := by
  let addr := items + BitVec.ofNat 64 (itemsOffset + 32 * index)
  let afterTest := state.advancePC
  let prior := (afterTest.writeReg64 .x7 (BitVec.ofNat 64 index)).advancePC
  let indexed := (prior.writeReg64 .x8 addr).advancePC
  let fetched := ((indexed.writeReg64 .x9 (BitVec.ofNat 64 (kindWord record.kind))).writeReg64
    .x10 (BitVec.ofNat 64 record.offset)).advancePC
  let flags := (Arm64.AddWithCarry64 (BitVec.ofNat 64 (kindWord record.kind)) (~~~1#64) true).2
  let compared := (fetched.setPState flags).advancePC
  let after := compared.setPC (if record.kind = .bytes then base + 0x288 else base + 0x2d0)
  have hasRecords : state.readReg64 .x7 ≠ 0 := by
    intro zero
    rw [cursor] at zero
    have numbers := congrArg BitVec.toNat zero
    have bound : index + 1 < 2 ^ 64 := indexFits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at numbers
    change index + 1 = 0 at numbers
    omega
  have first : Arm64.Step (program base) state afterTest := by
    have decode : imageInstruction 0x270 = some (.cbz .W64 false .x7 0xc0) := by decide +kernel
    have actual := step_loaded (offset := 0x270) (by decide) decode pc loaded running
    have nonzero : state.readReg64 .x7 ≠ 0#64 := hasRecords
    simpa [afterTest, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, nonzero] using actual
  have testPC : afterTest.pc = base + 0x274 := by simp [afterTest, pc, BitVec.add_assoc]
  have testCursor : afterTest.readReg64 .x7 = BitVec.ofNat 64 (index + 1) := by simpa [afterTest] using cursor
  have second : Arm64.Step (program base) afterTest prior := by
    have decode : imageInstruction 0x274 = some (.addSubImm .W64 .SUB .x7 .x7 1 false) := by decide +kernel
    have actual := step_loaded (offset := 0x274) (by decide) decode testPC loaded running
    have predecessor : BitVec.ofNat 64 (index + 1) - 1#64 = BitVec.ofNat 64 index := by
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (BitVec.ofNat 64 index) 1#64
    have subtract (value : BitVec 64) : (Arm64.AddWithCarry64 value 18446744073709551614#64 true).1 = value - 1#64 :=
      addWithCarry64_sub value 1#64
    simpa [prior, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, subtract, testCursor, predecessor] using actual
  have priorPC : prior.pc = base + 0x278 := by simp [prior, testPC, BitVec.add_assoc]
  have priorCursor : prior.readReg64 .x7 = BitVec.ofNat 64 index := by
    simp (config := {decide := true}) [prior, Arm64.Reg.x7]
  have priorTable : prior.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset := by
    simpa (config := {decide := true}) [prior, afterTest, Arm64.Reg.x3, Arm64.Reg.x7] using table
  have address : prior.readReg64 .x3 + (prior.readReg64 .x7 <<< 5) = addr := by
    rw [priorTable, priorCursor, BitVec.shiftLeft_eq_mul_twoPow]
    change items + BitVec.ofNat 64 itemsOffset + (BitVec.ofNat 64 index * BitVec.ofNat 64 32) = _
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm index]
  have third : Arm64.Step (program base) prior indexed := by
    have decode : imageInstruction 0x278 = some (.addSubShift .W64 .ADD .x8 .x3 .x7 .LSL 5) := by decide +kernel
    have actual := step_loaded (offset := 0x278) (by decide) decode priorPC loaded running
    simpa [indexed, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      unsigned_add_result, address] using actual
  have indexedPC : indexed.pc = base + 0x27c := by simp [indexed, priorPC, BitVec.add_assoc]
  have indexedAddr : indexed.readReg64 .x8 = addr := by
    simp (config := {decide := true}) [indexed, Arm64.Reg.x8]
  have addrOffset : addr + 8#64 = items + BitVec.ofNat 64 (itemsOffset + 32 * index + 8) := by
    change items + BitVec.ofNat 64 (itemsOffset + 32 * index) + BitVec.ofNat 64 8 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have canReadKind : indexed.mem.canRead (indexed.readReg64 .x8) 8 = true := by
    rw [indexedAddr]
    exact readKind
  have canReadOffset : indexed.mem.canRead (indexed.readReg64 .x8 + 8#64) 8 = true := by
    rw [indexedAddr, addrOffset]
    exact readOffset
  have rawKind : indexed.mem.read64 (indexed.readReg64 .x8) = BitVec.ofNat 64 (kindWord record.kind) := by
    rw [indexedAddr]
    exact read_word_at recordAt.1
  have rawOffset : indexed.mem.read64 (indexed.readReg64 .x8 + 8#64) = BitVec.ofNat 64 record.offset := by
    rw [indexedAddr, addrOffset]
    exact read_word_at recordAt.2.1
  have fourth : Arm64.Step (program base) indexed fetched := by
    have decode : imageInstruction 0x27c = some (.ldp .W64 false .x9 .x10 (.Offset .x8 0)) := by
      decide +kernel
    have actual := step_loaded (offset := 0x27c) (by decide) decode indexedPC loaded running
    simpa [fetched, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.Memory.readSized, Arm64.State.writeReg, canReadKind, canReadOffset, rawKind, rawOffset] using actual
  have fetchedPC : fetched.pc = base + 0x280 := by simp [fetched, indexedPC, BitVec.add_assoc]
  have fetchedKind : fetched.readReg64 .x9 = BitVec.ofNat 64 (kindWord record.kind) := by
    simp (config := {decide := true}) [fetched, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x30]
  have fifth : Arm64.Step (program base) fetched compared := by
    have decode : imageInstruction 0x280 = some (.addSubImm .W64 .SUBS .xzr .x9 1 false) := by decide +kernel
    have actual := step_loaded (offset := 0x280) (by decide) decode fetchedPC loaded running
    simpa [compared, flags, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, fetchedKind] using actual
  have comparedPC : compared.pc = base + 0x284 := by simp [compared, Arm64.State.setPState, fetchedPC, BitVec.add_assoc]
  have sixth : Arm64.Step (program base) compared after := by
    have decode : imageInstruction 0x284 = some (.bCond .NE 0x4c) := by decide +kernel
    have actual := step_loaded (offset := 0x284) (by decide) decode comparedPC loaded running
    have condition : Arm64.ConditionHolds .NE compared.pstate = decide (record.kind = .list) := by
      cases shape : record.kind <;>
        simp (config := {decide := true}) [compared, flags, kindWord, shape, Arm64.ConditionHolds,
          Arm64.State.setPState, Arm64.AddWithCarry64]
    have falls : compared.advancePC = compared.setPC (base + 0x288) := by
      unfold Arm64.State.advancePC Arm64.State.setPC
      rw [comparedPC, BitVec.add_assoc]
      rfl
    have jumps : compared.pc + 0x4c#64 = base + 0x2d0 := by
      rw [comparedPC, BitVec.add_assoc]
      rfl
    change Arm64.Step (program base) compared (if Arm64.ConditionHolds .NE compared.pstate
      then compared.setPC (compared.pc + 0x4c#64) else compared.advancePC) at actual
    rw [condition] at actual
    cases shape : record.kind <;> simpa [after, shape, falls, jumps] using actual
  have executed : Arm64.Steps (program base) state after :=
    .step first <|
    .step second <|
    .step third <|
    .step fourth <|
    .step fifth <|
    .step sixth (.refl _)
  have readPC (r : Arm64.Reg) (s : Arm64.State) (pc : Addr) :
      (s.setPC pc).readReg64 r = s.readReg64 r := by cases s; cases r <;> rfl
  have readFlags (r : Arm64.Reg) (s : Arm64.State) (flags : Arm64.PState) :
      (s.setPState flags).readReg64 r = s.readReg64 r := by cases s; cases r <;> rfl
  refine ⟨after, executed, rfl, rfl, running, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_8 =>
    intro P ret code grant
    let test : Arm64.Instr := .cbz .W64 false .x7 0xc0
    let decrement : Arm64.Instr := .addSubImm .W64 .SUB .x7 .x7 1 false
    let addressInst : Arm64.Instr := .addSubShift .W64 .ADD .x8 .x3 .x7 .LSL 5
    let pair : Arm64.Instr := .ldp .W64 false .x9 .x10 (.Offset .x8 0)
    let cmp : Arm64.Instr := .addSubImm .W64 .SUBS .xzr .x9 1 false
    let branch : Arm64.Instr := .bCond .NE 0x4c
    have pairAddress : (Arm64.evalAddrMode indexed (.Offset .x8 0)).1 = addr := by
      simpa [Arm64.evalAddrMode] using indexedAddr
    have protectedPair : ProtectedAccesses P pair indexed := by
      intro access member lane fits
      simp only [pair, dataAccesses, pairAddress, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · have laneFits : lane < 8 := fits
        exact (by simpa [addr, BitVec.ofNat_add, BitVec.add_assoc] using grant lane (by omega))
      · have laneFits : lane < 8 := fits
        have same : addr + 8#64 + BitVec.ofNat 64 lane =
            items + BitVec.ofNat 64 (itemsOffset + 32 * index + (8 + lane)) := by
          rw [addrOffset, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        change P (addr + 8#64 + BitVec.ofNat 64 lane)
        rw [same]
        exact grant (8 + lane) (by omega)
    have c1 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x270 = some test)
      pc loaded running (by exact running) first (by rfl) (fetch_protected code (by decide) pc)
      (by simp [test, ProtectedAccesses, dataAccesses])
    have c2 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x274 = some decrement)
      testPC (by exact loaded) (by exact running) (by exact running) second (by rfl)
      (fetch_protected code (by decide) testPC) (by simp [decrement, ProtectedAccesses, dataAccesses])
    have c3 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x278 = some addressInst)
      priorPC (by exact loaded) (by exact running) (by exact running) third (by rfl)
      (fetch_protected code (by decide) priorPC) (by simp [addressInst, ProtectedAccesses, dataAccesses])
    have c4 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x27c = some pair)
      indexedPC (by exact loaded) (by exact running) (by exact running) fourth (by rfl)
      (fetch_protected code (by decide) indexedPC) protectedPair
    have c5 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x280 = some cmp)
      fetchedPC (by exact loaded) (by exact running) (by exact running) fifth (by rfl)
      (fetch_protected code (by decide) fetchedPC) (by simp [cmp, ProtectedAccesses, dataAccesses])
    have c6 := ProtectedRetirement.of_step (by decide) (by decide +kernel : imageInstruction 0x284 = some branch)
      comparedPC (by exact loaded) (by exact running) (by exact running) sixth (by rfl)
      (fetch_protected code (by decide) comparedPC) (by simp [branch, ProtectedAccesses, dataAccesses])
    refine ⟨_, .next c1 rfl (.next c2 rfl (.next c3 rfl (.next c4 rfl
      (.next c5 rfl (.next c6 rfl (.empty _)))))), rfl, ?_, ?_, ?_⟩
    · intro event member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event member target seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact (List.not_mem_nil seen).elim
      simp only [observation, pair, dataAccesses, pairAddress] at seen
      change target ∈ ((List.range 8).map (fun k => addr + BitVec.ofNat 64 k)) ++
        ((List.range 8).map (fun k => addr + 8#64 + BitVec.ofNat 64 k)) at seen
      rcases List.mem_append.mp seen with firstLane | secondLane
      · obtain ⟨lane, fits, rfl⟩ := List.mem_map.mp firstLane
        have lt := List.mem_range.mp fits
        exact ⟨lane, by omega, by simp [addr, BitVec.ofNat_add, BitVec.add_assoc]⟩
      · obtain ⟨lane, fits, rfl⟩ := List.mem_map.mp secondLane
        have lt := List.mem_range.mp fits
        exact ⟨8 + lane, by omega, by rw [addrOffset, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]⟩
    · change [measureEvent state.pc state.sp, measureEvent afterTest.pc state.sp, measureEvent prior.pc state.sp,
        measureEvent indexed.pc state.sp (measureByteRange (indexed.readReg64 .x8 + 0#64) 8 ++
          measureByteRange (indexed.readReg64 .x8 + 0#64 + 8#64) 8),
        measureEvent fetched.pc state.sp, measureEvent compared.pc state.sp] = _
      rw [pc, testPC, priorPC, indexedPC, fetchedPC, comparedPC, indexedAddr]
      simp [measureDispatchEvents, measureSiteEvent, measureEvent, addr]
  all_goals simp (config := {decide := true}) [after, compared, fetched, indexed, prior, afterTest,
    addr, readPC, readFlags, Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x6,
    Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x30]

end Rlp.ARM64
