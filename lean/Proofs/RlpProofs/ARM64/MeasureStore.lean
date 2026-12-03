import RlpProofs.ARM64.Layout
import Proofs.ARM64.ImportedFetchMemory

namespace Rlp.ARM64

open Crypto.ARM64.Imported

def storeLength : Arm64.Instr :=
  .str .X64 .x13 (.RegOffset .x6 .x7 .UXTX 3)

set_option maxRecDepth 16384 in
theorem storeLength_decoded : imageInstruction 0x328 = some storeLength := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem restart_decoded : imageInstruction 0x32c = some (.b (-188#64)) := by
  decide +kernel

theorem scratch_slot {state : Arm64.State} {scratch : Addr} {index : Nat}
    (table : state.readReg64 .x6 = scratch + 8) (position : state.readReg64 .x7 = BitVec.ofNat 64 index) :
    state.readReg64 .x6 + (state.readReg64 .x7 <<< 3) = scratch + BitVec.ofNat 64 (8 + 8 * index) := by
  rw [table, position, BitVec.shiftLeft_eq_mul_twoPow]
  change scratch + BitVec.ofNat 64 8 + (BitVec.ofNat 64 index * BitVec.ofNat 64 8) = _
  rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm index]

def storedMeasure (base scratch : Addr) (state : Arm64.State) (index value : Nat) : Arm64.State :=
  let addr := scratch + BitVec.ofNat 64 (8 + 8 * index)
  ((state.setMem (state.mem.write64 addr (BitVec.ofNat 64 value))).advancePC).setPC (base + 0x270)

set_option maxRecDepth 16384 in
/-- Store one computed length in its scratch slot, then return to the reverse
record loop. The asserted layout is a consequence of the two recorded steps. -/
theorem measure_store {base scratch : Addr} {state : Arm64.State} {index value : Nat}
    (pc : state.pc = base + 0x328) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x6 = scratch + 8) (position : state.readReg64 .x7 = BitVec.ofNat 64 index)
    (length : state.readReg64 .x13 = BitVec.ofNat 64 value) (fits : value < 2 ^ 64)
    (capacity : state.mem.canWrite (scratch + BitVec.ofNat 64 (8 + 8 * index)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.pc = base + 0x270 ∧
      after.status = .Running ∧ after.sp = state.sp ∧ after.regs = state.regs ∧
      after.mem = state.mem.write64 (scratch + BitVec.ofNat 64 (8 + 8 * index)) (BitVec.ofNat 64 value) ∧
      Rlp.Layout.WordAt (machineMemory after) scratch (8 + 8 * index) value ∧
      after = storedMeasure base scratch state index value := by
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
  have storedPC : stored.pc = base + 0x32c := by simp [stored, Arm64.State.setMem, pc, BitVec.add_assoc]
  have branchStep : Arm64.Step (program base) stored after := by
    have actual := step_loaded (offset := 0x32c) (by decide) restart_decoded storedPC storedLoaded
      (by exact running)
    simpa [after, Arm64.Program.evalInst, Arm64.execInstWithSvc, storedPC, BitVec.add_assoc] using actual
  refine ⟨after, .step storedStep (.step branchStep (.refl _)), rfl, running, rfl, rfl, rfl, ?_, rfl⟩
  exact write_word_at state scratch (8 + 8 * index) value fits

end Rlp.ARM64
