import RlpProofs.ARM64.MeasureEntry
import RlpProofs.ARM64.Fragment
import RlpProofs.ARM64.MeasureTraceSingleton
import RlpProofs.ARM64.MeasureAccess
import Proofs.ARM64.ImportedArithmetic

namespace Rlp.ARM64

open Rlp.Layout Crypto.ARM64.Imported

private theorem lengthIsOne (word : BitVec 64) :
    (Arm64.AddWithCarry64 word (~~~1#64) true).2.z = (word == 1#64) := by
  change ((Arm64.AddWithCarry64 word (~~~1#64) true).1 == 0#64) = (word == 1#64)
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro zero
    have added := congrArg (· + 1#64) zero
    simpa [BitVec.sub_add_cancel] using added
  · intro one
    simp [one]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
/-- The recorded byte-string path loads its length. Only a singleton can
enter the path that inspects the first payload byte. -/
theorem measure_leaf_length {base items : Addr} {state : Arm64.State} {itemsOffset index length : Nat}
    (pc : state.pc = base + 0x288) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (record : state.readReg64 .x8 = items + BitVec.ofNat 64 (itemsOffset + 32 * index))
    (word : WordAt (machineMemory state) items (itemsOffset + 32 * index + 16) length)
    (readable : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧ after.regs = (state.writeReg64 .x11 (BitVec.ofNat 64 length)).regs ∧
      after.pc = (if length = 1 then base + 0x294 else base + 0x2a8) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ lane, lane < 8 → P (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16 + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 3 ∧
          (∀ event ∈ trace, event.writes = []) ∧
          ReadsFrom trace (fun a => a ∈ measureByteRange
            (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16)) 8) ∧
          trace = measureLeafLoadEvents base state.sp
            (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16))) := by
  let withLength := readWordResult state 11 8 16
  let flags := (Arm64.AddWithCarry64 (BitVec.ofNat 64 length) (~~~1#64) true).2
  let tested := (withLength.setPState flags).advancePC
  let after := tested.setPC (if length = 1 then base + 0x294 else base + 0x2a8)
  have address : state.readReg64 .x8 + 16#64 =
      items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16) := by
    rw [record, BitVec.add_assoc]
    change items + (BitVec.ofNat 64 (itemsOffset + 32 * index) + BitVec.ofNat 64 16) = _
    rw [← BitVec.ofNat_add]
  have first : Arm64.Step (program base) state withLength :=
    readWord_step (offset := 0x288) (by decide) (by decide +kernel) pc loaded running
      (show state.mem.canRead (state.readReg64 .x8 + 16#64) 8 = true by rw [address]; exact readable)
  have loadPC : withLength.pc = base + 0x28c := by simp [withLength, readWordResult, pc, BitVec.add_assoc]
  have rawLength : state.mem.read64 (state.readReg64 .x8 + 16#64) = BitVec.ofNat 64 length := by
    rw [address]
    exact read_word_at word
  have hasLength : withLength.readReg64 .x11 = BitVec.ofNat 64 length := by
    simpa (config := {decide := true}) [withLength, readWordResult, Arm64.Reg.x11] using rawLength
  have second : Arm64.Step (program base) withLength tested := by
    have decode : imageInstruction 0x28c = some (.addSubImm .W64 .SUBS .xzr .x11 1 false) := by decide +kernel
    have actual := step_loaded (offset := 0x28c) (by decide) decode loadPC loaded running
    simpa [tested, flags, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, hasLength] using actual
  have testedPC : tested.pc = base + 0x290 := by simp [tested, Arm64.State.setPState, loadPC, BitVec.add_assoc]
  have wordEq : BitVec.ofNat 64 length = 1#64 ↔ length = 1 := by
    constructor
    · intro one
      have sizeBound : length < 2 ^ 64 := word.1
      have result := congrArg BitVec.toNat one
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sizeBound] at result
      exact result
    · intro one
      rw [one]
  have branch : Arm64.Step (program base) tested after := by
    have decode : imageInstruction 0x290 = some (.bCond .NE 0x18) := by decide +kernel
    have actual := step_loaded (offset := 0x290) (by decide) decode testedPC loaded running
    have setPC : tested.advancePC = tested.setPC (base + 0x294) := by
      unfold Arm64.State.advancePC Arm64.State.setPC
      rw [testedPC, BitVec.add_assoc]
      rfl
    have jumps : tested.pc + 0x18#64 = base + 0x2a8 := by
      rw [testedPC, BitVec.add_assoc]
      rfl
    have condition : Arm64.ConditionHolds .NE tested.pstate = decide (length ≠ 1) := by
      have beq : (BitVec.ofNat 64 length == 1#64) = decide (length = 1) := by
        apply Bool.eq_iff_iff.mpr
        simp [wordEq]
      change (!flags.z) = _
      unfold flags
      rw [lengthIsOne, beq, decide_not]
    change Arm64.Step (program base) tested (if Arm64.ConditionHolds .NE tested.pstate
      then tested.setPC (tested.pc + 0x18#64) else tested.advancePC) at actual
    rw [condition] at actual
    by_cases singleton : length = 1 <;>
      simpa [after, singleton, jumps, setPC] using actual
  refine ⟨after, .step first (.step second (.step branch (.refl _))), rfl, rfl, running, ?_, rfl, ?_⟩
  · have updated : withLength.regs = (state.writeReg64 .x11 (BitVec.ofNat 64 length)).regs := by
      unfold withLength readWordResult
      change (state.writeReg64 .x11 (state.mem.read64 (state.readReg64 .x8 + 16#64))).advancePC.regs = _
      rw [rawLength]
      rfl
    exact updated
  · intro P ret code grant
    let load : Arm64.Instr := .ldr .W64 .X64 false .x11 (.Offset .x8 16)
    let cmp : Arm64.Instr := .addSubImm .W64 .SUBS .xzr .x11 1 false
    let test : Arm64.Instr := .bCond .NE 0x18
    have head := ProtectedRetirement.of_step (by decide)
      (by decide +kernel : imageInstruction 0x288 = some load) pc loaded running
      (by exact running) first (by rfl) (fetch_protected code (by decide) pc) (by
        simp [ProtectedAccesses, dataAccesses, load, Arm64.evalAddrMode, Arm64.MemWidth.bytes]
        intro lane inside
        rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact grant lane inside)
    have compared := ProtectedRetirement.of_step (by decide)
      (by decide +kernel : imageInstruction 0x28c = some cmp) loadPC (by exact loaded)
      (by exact running) (by exact running) second (by rfl) (fetch_protected code (by decide) loadPC)
      (by simp [ProtectedAccesses, dataAccesses, cmp])
    have checkedTest := ProtectedRetirement.of_step (by decide)
      (by decide +kernel : imageInstruction 0x290 = some test) testedPC (by exact loaded)
      (by exact running) (by exact running) branch (by rfl) (fetch_protected code (by decide) testedPC)
      (by simp [ProtectedAccesses, dataAccesses, test])
    refine ⟨_, .next head rfl (.next compared rfl (.next checkedTest rfl (.empty _))), rfl, ?_, ?_, ?_⟩
    · intro event member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl
    · apply ReadsFrom.of_flatMap ?_ (fun _ h => h)
      change measureByteRange (state.readReg64 .x8 + 16#64) 8 ++ [] = _
      rw [List.append_nil, address]
    · change [measureEvent state.pc state.sp
        (measureByteRange (state.readReg64 .x8 + 16#64) 8),
        measureEvent withLength.pc state.sp, measureEvent tested.pc state.sp] = _
      rw [pc, loadPC, testedPC, address]
      rfl

@[local simp] private theorem readReg64_setPState (s : Arm64.State) (flags : Arm64.PState) (r : Arm64.Reg) :
    (s.setPState flags).readReg64 r = s.readReg64 r := by
  cases s
  cases r <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
/-- The singleton path tests the one payload byte. Bytes below 0x80 have
encoded length one. Other bytes proceed to the standard prefix calculation. -/
theorem measure_singleton {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x294) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (readable : state.mem.canRead (state.readReg64 .x5 + state.readReg64 .x10) 1 = true) :
    let byte := state.mem.read8 (state.readReg64 .x5 + state.readReg64 .x10)
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧
      after.pc = (if byte.toNat < 128 then base + 0x328 else base + 0x2a8) ∧
      (byte.toNat < 128 → after.readReg64 .x13 = 1#64) ∧
      after.readReg64 .x11 = state.readReg64 .x11 ∧ KeepsRegs measureRegs state after ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        P (state.readReg64 .x5 + state.readReg64 .x10) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧
          trace.length = (if byte.toNat < 128 then 5 else 3) ∧
          trace.flatMap (·.reads) = [state.readReg64 .x5 + state.readReg64 .x10] ∧
          (∀ event ∈ trace, event.writes = []) ∧
          trace = measureSingletonEvents base state.sp (state.readReg64 .x5 + state.readReg64 .x10)
            (decide (byte.toNat < 128))) := by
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
  have tracked {P : Addr → Prop} {ret : Addr} (code : CodeProtected P base)
      (grant : P (state.readReg64 .x5 + state.readReg64 .x10)) :
      ∃ trace, ProtectedPrefix P base ret state trace (singletonEndpoint base state) ∧
        trace.length = (if byte.toNat < 128 then 5 else 3) ∧
        trace.flatMap (·.reads) = [state.readReg64 .x5 + state.readReg64 .x10] ∧
        (∀ event ∈ trace, event.writes = []) ∧
        trace = measureSingletonEvents base state.sp (state.readReg64 .x5 + state.readReg64 .x10)
          (decide (byte.toNat < 128)) := by
    obtain ⟨after, trace, path, len, _, _, _, _, reads, writes, endState, actual⟩ :=
      measure_singleton_trace (ret := ret) pc loaded running code readable grant
    rw [endState] at path
    exact ⟨trace, path, len, reads, (fun e h => (writes e h).1), actual⟩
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
    refine ⟨after, .step first (.step second (.step branch (.step move (.step jump (.refl _))))),
      rfl, rfl, running, ?_, (fun _ => ?_), ?_, ?_, ?_⟩
    · change after.pc = (if byte.toNat < 128 then base + 0x328 else base + 0x2a8)
      rw [if_pos small]
      rfl
    · change one.readReg64 .x13 = 1#64
      simp (config := {decide := true}) [one, Arm64.Reg.x13]
    · change one.readReg64 .x11 = state.readReg64 .x11
      simp (config := {decide := true}) [one, selected, tested, fetched, Arm64.Reg.x11,
        Arm64.Reg.x12, Arm64.Reg.x13]
    · intro r kept
      change one.readReg64 (.gpr r) = state.readReg64 (.gpr r)
      simp [measureRegs] at kept
      rcases kept with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) [one, selected, tested, fetched, Arm64.Reg.x12,
          Arm64.Reg.x13]
    · have endState : after = singletonEndpoint base state := by
        unfold singletonEndpoint
        rw [if_pos (show (state.mem.read8 _).toNat < 128 from small)]
      rw [endState]
      exact @tracked
  · have large : 128 ≤ byte.toNat := by omega
    simp only [decide_eq_true_eq, if_pos large] at branch
    let after := tested.setPC (tested.pc + 0xc)
    refine ⟨after, .step first (.step second (.step branch (.refl _))), rfl, rfl, running,
      ?_, (fun impossible => (small impossible).elim), ?_, ?_, ?_⟩
    · change tested.pc + 0xc = _
      rw [testedPC, BitVec.add_assoc, if_neg small]
      rfl
    · change tested.readReg64 .x11 = state.readReg64 .x11
      simp (config := {decide := true}) [tested, fetched, Arm64.Reg.x11, Arm64.Reg.x12]
    · intro r kept
      change tested.readReg64 (.gpr r) = state.readReg64 (.gpr r)
      simp [measureRegs] at kept
      rcases kept with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) [tested, fetched, Arm64.Reg.x12]

    · have endState : after = singletonEndpoint base state := by
        unfold singletonEndpoint
        rw [if_neg (show ¬ (state.mem.read8 _).toNat < 128 from small)]
      rw [endState]
      exact @tracked

end Rlp.ARM64
