import RlpProofs.ARM64.MeasurePath
import RlpProofs.ARM64.MeasureEntry
import RlpProofs.ARM64.Overflow
import RlpProofs.ARM64.EncodeSizeEvent

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
/-- The encode-size wrapper branches on the status returned by the actual
measure call. A failure skips the root length load and the output store. -/
theorem encode_size_measure_status {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x368) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base) :
    let pc' := if state.readReg64 .x0 = 0#64 then base + 0x36c else base + 0x37c
    let after := state.setPC pc'
    ∃ event, ProtectedPrefix P base ret state [event] after ∧
      event = measureEvent state.pc state.sp := by
  let inst : Arm64.Instr := .cbz .W64 true .x0 0x14
  have decoded : imageInstruction 0x368 = some inst := by decide +kernel
  have step := step_loaded (by decide) decoded pc loaded running
  have target : state.pc + 0x14#64 = base + 0x37c := by
    rw [pc, BitVec.add_assoc]
    rfl
  have fall : state.advancePC = state.setPC (base + 0x36c) := by
    unfold Arm64.State.advancePC Arm64.State.setPC
    rw [pc, BitVec.add_assoc]
    rfl
  let after := state.setPC (if state.readReg64 .x0 = 0#64 then base + 0x36c else base + 0x37c)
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
theorem encode_size_read_root {P : Addr → Prop} {base ret scratch : Addr} {root : Nat}
    {state : Arm64.State}
    (pc : state.pc = base + 0x36c) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (pointer : state.readReg64 .x19 = scratch)
    (word : WordAt (machineMemory state) scratch 8 root)
    (readable : state.mem.canRead (scratch + 8) 8 = true)
    (slot : ∀ lane, lane < 8 → P (scratch + 8 + BitVec.ofNat 64 lane)) :
    ∃ after event, ProtectedPrefix P base ret state [event] after ∧
      after.pc = base + 0x370 ∧ after.readReg64 .x9 = BitVec.ofNat 64 root ∧
      after.mem = state.mem ∧ after.sp = state.sp ∧ after.status = .Running ∧
      event.reads = measureByteRange (scratch + 8) 8 ∧ event.writes = [] ∧
      after = readWordResult state 9 19 8 ∧
      event = measureEvent (base + 0x36c) state.sp (measureByteRange (scratch + 8) 8) := by
  let inst : Arm64.Instr := .ldr .W64 .X64 false .x9 (.Offset .x19 8)
  have decoded : imageInstruction 0x36c = some inst := by decide +kernel
  let after := readWordResult state 9 19 8
  have physical : Arm64.Step (program base) state after :=
    readWord_step (offset := 0x36c) (by decide) decoded pc loaded running
      (by simpa [Arm64.Reg.x19, pointer] using readable)
  have access : ProtectedAccesses P inst state := by
    simp [ProtectedAccesses, dataAccesses, inst, Arm64.evalAddrMode, Arm64.MemWidth.bytes]
    intro lane fits
    rw [show state.readReg64 .x19 + 8#64 = scratch + 8 from congrArg (· + 8) pointer]
    exact slot lane fits
  have step := ProtectedRetirement.of_step (by decide) decoded pc loaded running (by exact running)
    physical (by rfl) (fetch_protected code (by decide) pc) access
  refine ⟨after, observation inst state, .next step rfl (.empty _), ?_, ?_, rfl, rfl, running, ?_, rfl, rfl, ?_⟩
  · simp [after, readWordResult, pc, BitVec.add_assoc]
  · have look : state.mem.read64 (state.readReg64 .x19 + 8#64) = BitVec.ofNat 64 root := by
      rw [pointer]
      exact read_word_at word
    simpa (config := {decide := true}) [after, readWordResult, Arm64.Reg.x9, Arm64.Reg.x19] using look
  · change measureByteRange (state.readReg64 .x19 + 8#64) 8 = _
    rw [pointer]
    rfl

  · change measureEvent state.pc state.sp (measureByteRange (state.readReg64 .x19 + 8) 8) = _
    rw [pc, pointer]

set_option maxRecDepth 16384 in
/-- The admitted size store writes exactly the u64 field and advances to
the wrapper epilogue. -/
theorem encode_size_write_result {P : Addr → Prop} {base ret out : Addr} {size : Nat}
    {state : Arm64.State}
    (pc : state.pc = base + 0x378) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (pointer : state.readReg64 .x20 = out) (value : state.readReg64 .x9 = BitVec.ofNat 64 size)
    (fits : size < wordLimit) (writable : state.mem.canWrite out 8 = true)
    (grant : ∀ lane, lane < 8 → P (out + BitVec.ofNat 64 lane)) :
    let after := (state.setMem (state.mem.write64 out (BitVec.ofNat 64 size))).advancePC
    ∃ e, ProtectedPrefix P base ret state [e] after ∧ after.pc = base + 0x37c ∧
      WordAt (machineMemory after) out 0 size ∧ e.reads = [] ∧ e.writes = measureByteRange out 8 ∧
      e = encodeSizeStore (base + 0x378) state.sp out := by
  let inst : Arm64.Instr := .str .X64 .x9 (.Offset .x20 0)
  have decoded : imageInstruction 0x378 = some inst := by decide +kernel
  let after := (state.setMem (state.mem.write64 out (BitVec.ofNat 64 size))).advancePC
  have physical : Arm64.Step (program base) state after := by
    have actual := step_loaded (by decide) decoded pc loaded running
    simpa [inst, after, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execStr,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.MemWidth.bytes, Arm64.Memory.writeSized, pointer, value, writable] using actual
  have access : ProtectedAccesses P inst state := by
    simp [ProtectedAccesses, inst, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, pointer]
    exact grant
  have one := ProtectedRetirement.of_step (by decide) decoded pc loaded running (by exact running)
    physical (by rfl) (fetch_protected code (by decide) pc) access
  refine ⟨observation inst state, .next one rfl (.empty _), ?_, ?_, rfl, ?_, ?_⟩
  · simp [after, Arm64.State.setMem, pc, BitVec.add_assoc]
  · have word := write_word_at state out 0 size fits
    simpa [after, machineMemory] using word
  · simp [observation, dataAccesses, inst, Arm64.evalAddrMode, Arm64.MemWidth.bytes, pointer]
    rfl

  · simp [encodeSizeStore, observation, inst, dataAccesses, Arm64.evalAddrMode,
      Arm64.MemWidth.bytes, pointer, pc, measureEvent, timingInputs]
    exact ⟨rfl, rfl⟩

set_option maxRecDepth 16384 in
/-- The native size-overflow branch writes status seven, leaves the output
untouched, and then joins the same epilogue as the successful path. -/
theorem encode_size_overflow_route {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x388) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base) :
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
      after.pc = base + 0x37c ∧ after.readReg64 .x0 = 7#64 ∧ after.mem = state.mem ∧
      after.sp = state.sp ∧ after.status = .Running ∧
      (∀ e ∈ trace, e.reads = [] ∧ e.writes = []) ∧
      after = ((state.writeReg64 .x0 7).advancePC).setPC (base + 0x37c) ∧
      trace = [measureEvent (base + 0x388) state.sp, measureEvent (base + 0x38c) state.sp] := by
  let setStatus : Arm64.Instr := .moveWide .W64 .MOVZ .x0 7 0
  let branch : Arm64.Instr := .b (-16#64)
  have moveDecoded : imageInstruction 0x388 = some setStatus := by decide +kernel
  have branchDecoded : imageInstruction 0x38c = some branch := by decide +kernel
  let one := (state.writeReg64 .x0 7).advancePC
  let after := one.setPC (base + 0x37c)
  have move : Arm64.Step (program base) state one := by
    have actual := step_loaded (by decide) moveDecoded pc loaded running
    simpa [setStatus, one, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.execMoveWide, Arm64.State.writeReg] using actual
  have next : one.pc = base + 0x38c := by simp [one, pc, BitVec.add_assoc]
  have jump : Arm64.Step (program base) one after := by
    have actual := step_loaded (by decide) branchDecoded next (by exact loaded) (by exact running)
    simpa [branch, after, Arm64.Program.evalInst, Arm64.execInstWithSvc, next, BitVec.add_assoc] using actual
  have head := ProtectedRetirement.of_step (by decide) moveDecoded pc loaded running (by exact running)
    move (by rfl) (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses, setStatus, dataAccesses])
  have tail := ProtectedRetirement.of_step (by decide) branchDecoded next (by exact loaded) (by exact running)
    (by exact running) jump (by rfl) (fetch_protected code (by decide) next)
    (by simp [ProtectedAccesses, branch, dataAccesses])
  refine ⟨after, _, .next head rfl (.next tail rfl (.empty _)), rfl, rfl, ?_, rfl, rfl, running, ?_, rfl, ?_⟩
  · change one.readReg64 .x0 = 7#64
    simp (config := {decide := true}) [one, Arm64.Reg.x0]
  · intro e h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

  · change [measureEvent state.pc state.sp, measureEvent one.pc state.sp] = _
    rw [pc, next]

end Rlp.ARM64
