import RlpProofs.ARM64.MeasureTraceModel
import RlpProofs.ARM64.MeasureStore

namespace Rlp.ARM64

open Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
/-- The reverse loop's concrete store initializes exactly the addressed
scratch slot. Its two-retirement trace exposes all eight written addresses. -/
theorem measure_store_trace {P : Addr → Prop} {base ret scratch : Addr} {state : Arm64.State}
    {index value : Nat}
    (pc : state.pc = base + 0x328) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (table : state.readReg64 .x6 = scratch + 8) (position : state.readReg64 .x7 = BitVec.ofNat 64 index)
    (length : state.readReg64 .x13 = BitVec.ofNat 64 value) (fits : value < 2 ^ 64)
    (capacity : state.mem.canWrite (scratch + BitVec.ofNat 64 (8 + 8 * index)) 8 = true)
    (grant : ∀ lane, lane < 8 → P (scratch + BitVec.ofNat 64 (8 + 8 * index + lane))) :
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
      after.pc = base + 0x270 ∧ after.status = .Running ∧ after.sp = state.sp ∧
      after.regs = state.regs ∧ after.vregs = state.vregs ∧
      after.mem = state.mem.write64 (scratch + BitVec.ofNat 64 (8 + 8 * index)) (BitVec.ofNat 64 value) ∧
      Rlp.Layout.WordAt (machineMemory after) scratch (8 + 8 * index) value ∧
      (∀ event ∈ trace, event.reads = [] ∧ event.sp = state.sp) ∧
      trace.flatMap (·.writes) = (List.range 8).map
        (fun lane => scratch + BitVec.ofNat 64 (8 + 8 * index + lane)) ∧
      after = storedMeasure base scratch state index value ∧
      trace = measureStoreEvents base state.sp scratch index := by
  let addr := scratch + BitVec.ofNat 64 (8 + 8 * index)
  let stored := (state.setMem (state.mem.write64 addr (BitVec.ofNat 64 value))).advancePC
  let after := stored.setPC (base + 0x270)
  have address := scratch_slot table position
  have storedStep : Arm64.Step (program base) state stored := by
    have actual := step_loaded (offset := 0x328) (by decide) storeLength_decoded pc loaded running
    simpa [storeLength, stored, addr, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.MemWidth.bytes, Arm64.Memory.writeSized, address, length, capacity] using actual
  have storedLoaded : (program base).CodeLoaded stored.mem :=
    codeLoaded_writeSized loaded .X64 addr (BitVec.ofNat 64 value) capacity
  have storedPC : stored.pc = base + BitVec.ofNat 64 0x32c := by
    simp [stored, Arm64.State.setMem, pc, BitVec.add_assoc]
  have branchStep : Arm64.Step (program base) stored after := by
    have actual := step_loaded (offset := 0x32c) (by decide) restart_decoded storedPC storedLoaded
      (by exact running)
    simpa [after, Arm64.Program.evalInst, Arm64.execInstWithSvc, storedPC, BitVec.add_assoc] using actual
  have access : ProtectedAccesses P storeLength state := by
    simp [ProtectedAccesses, storeLength, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.MemWidth.bytes, address]
    intro i lane
    exact (by simpa [BitVec.ofNat_add, BitVec.add_assoc] using grant i lane)
  have checked1 := ProtectedRetirement.of_step (by decide) storeLength_decoded pc loaded running
    (by exact running) storedStep (by rfl) (fetch_protected code (by decide) pc) access
  have checked2 := ProtectedRetirement.of_step (by decide) restart_decoded storedPC storedLoaded
    (by exact running) (by exact running) branchStep (by rfl) (fetch_protected code (by decide) storedPC)
    (by simp [ProtectedAccesses, dataAccesses])
  refine ⟨after, _, .next checked1 rfl (.next checked2 rfl (.empty _)), rfl, rfl, running,
    rfl, rfl, rfl, rfl, write_word_at state scratch (8 + 8 * index) value fits, ?_, ?_, rfl, ?_⟩
  · intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp [observation, storeLength, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.MemWidth.bytes, address]
    change (List.range 8).map (fun lane => (scratch + BitVec.ofNat 64 (8 + 8 * index)) +
      BitVec.ofNat 64 lane) = _
    simp only [BitVec.ofNat_add, BitVec.add_assoc]

  · have exactStore : observation storeLength state =
        measureSiteEvent base state.sp 0x328 [] (measureByteRange (scratch + BitVec.ofNat 64 (8 + 8 * index)) 8) := by
      simp [observation, storeLength, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
        Arm64.MemWidth.bytes, address, pc, measureSiteEvent, measureEvent, timingInputs]
      exact ⟨rfl, rfl⟩
    change [observation storeLength state, measureEvent stored.pc state.sp] = _
    rw [exactStore, storedPC]
    rfl

end Rlp.ARM64
