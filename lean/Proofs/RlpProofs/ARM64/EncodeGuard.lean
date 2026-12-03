import RlpProofs.ARM64.MeasurePath
import RlpProofs.ARM64.MeasureEntry
import RlpProofs.ARM64.Overflow

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
/-- The encode wrapper branches on the status returned by the actual
measure call. A failure skips the root length load and the output store. -/
theorem encode_measure_status {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x3b4) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base) :
    let pc' := if state.readReg64 .x0 = 0#64 then base + 0x3b8 else base + 0x518
    let after := state.setPC pc'
    ∃ event, ProtectedPrefix P base ret state [event] after ∧
      event = measureEvent state.pc state.sp := by
  let inst : Arm64.Instr := .cbz .W64 true .x0 0x164
  have decoded : imageInstruction 0x3b4 = some inst := by decide +kernel
  have step := step_loaded (by decide) decoded pc loaded running
  have target : state.pc + 0x164#64 = base + 0x518 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have fall : state.advancePC = state.setPC (base + 0x3b8) := by
    unfold Arm64.State.advancePC Arm64.State.setPC
    rw [pc, BitVec.add_assoc]
    rfl
  let after := state.setPC (if state.readReg64 .x0 = 0#64 then base + 0x3b8 else base + 0x518)
  have physical : Arm64.Step (program base) state after := by
    by_cases ok : state.readReg64 .x0 = 0#64
    · simpa [inst, after, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, ok, fall] using step
    · simpa [inst, after, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, ok, target] using step
  have protectedStep := ProtectedRetirement.of_step (by decide) decoded pc loaded running (by exact running)
    physical (by rfl) (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses, dataAccesses, inst])
  exact ⟨observation inst state, .next protectedStep rfl (.empty _), rfl⟩

set_option maxRecDepth 16384 in
/-- On measure success, the wrapper loads the actual root-length slot with
a single protected retirement. -/
theorem encode_read_root {P : Addr → Prop} {base ret scratch : Addr} {root : Nat}
    {state : Arm64.State}
    (pc : state.pc = base + 0x3b8) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (pointer : state.readReg64 .x21 = scratch)
    (word : WordAt (machineMemory state) scratch 8 root)
    (readable : state.mem.canRead (scratch + 8) 8 = true)
    (slot : ∀ lane, lane < 8 → P (scratch + 8 + BitVec.ofNat 64 lane)) :
    ∃ after event, ProtectedPrefix P base ret state [event] after ∧
      after.pc = base + 0x3bc ∧ after.readReg64 .x9 = BitVec.ofNat 64 root ∧
      after.mem = state.mem ∧ after.sp = state.sp ∧ after.status = .Running ∧
      event.reads = measureByteRange (scratch + 8) 8 ∧ event.writes = [] ∧
      after = readWordResult state 9 21 8 ∧
      event = measureEvent state.pc state.sp (measureByteRange (scratch+8#64) 8) := by
  let inst : Arm64.Instr := .ldr .W64 .X64 false .x9 (.Offset .x21 8)
  have decoded : imageInstruction 0x3b8 = some inst := by decide +kernel
  let after := readWordResult state 9 21 8
  have physical : Arm64.Step (program base) state after :=
    readWord_step (offset := 0x3b8) (by decide) decoded pc loaded running
      (by simpa [Arm64.Reg.x21, pointer] using readable)
  have access : ProtectedAccesses P inst state := by
    simp [ProtectedAccesses, dataAccesses, inst, Arm64.evalAddrMode, Arm64.MemWidth.bytes]
    intro lane fits
    rw [show state.readReg64 .x21 + 8#64 = scratch + 8 from congrArg (· + 8) pointer]
    exact slot lane fits
  have step := ProtectedRetirement.of_step (by decide) decoded pc loaded running (by exact running)
    physical (by rfl) (fetch_protected code (by decide) pc) access
  refine ⟨after, observation inst state, .next step rfl (.empty _), ?_, ?_, rfl, rfl, running, ?_, rfl, rfl, ?_⟩
  · simp [after, readWordResult, pc, BitVec.add_assoc]
  · have look : state.mem.read64 (state.readReg64 .x21 + 8#64) = BitVec.ofNat 64 root := by
      rw [pointer]
      exact read_word_at word
    simpa (config := {decide := true}) [after, readWordResult, Arm64.Reg.x9, Arm64.Reg.x21] using look
  · change measureByteRange (state.readReg64 .x21 + 8#64) 8 = _
    rw [pointer]
    rfl
  · simp [observation, inst, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      measureEvent, timingInputs, Arm64.Reg.x21, pointer]
    exact ⟨rfl, rfl⟩

end Rlp.ARM64
