import RlpProofs.ARM64.Fragment
import RlpProofs.ARM64.Arithmetic
import Proofs.ARM64.ImportedArithmetic

namespace Rlp.ARM64

open Crypto.ARM64.Imported (nonvolatile)

def sizeComparison : List Arm64.Instr :=
  [.bitfield .W64 .UBFM .x7 .x4 61 60,
   .addSubImm .W64 .ADD .x7 .x7 8 false,
   .addSubShift .W64 .SUBS .xzr .x6 .x7 .LSL 0]

set_option maxRecDepth 16384 in
theorem sizeComparison_checked : CheckedFragment 0x258 sizeComparison := by
  unfold sizeComparison
  repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog state; cases state; exact ⟨rfl, rfl, rfl⟩)
    | decide +kernel

private theorem leftShift3 (dst source : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst source 61 60 = source <<< 3 := by
  simp (config := {decide := true}) [Arm64.evalBitfield]

private theorem scratch_size_word (count : BitVec 64) (bound : count.toNat < 2 ^ 59) :
    ((count <<< 3) + 8#64).toNat = 8 + 8 * count.toNat := by
  have shifted : (count <<< 3).toNat = count.toNat * 8 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toNat_mul]
    change (count.toNat * 8) % 2 ^ 64 = count.toNat * 8
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add_of_lt (by rw [shifted]; change _ + 8 < 2 ^ 64; omega), shifted]
  change _ + 8 = _
  omega

theorem sizeComparison_carry (base : Addr) (state : Arm64.State)
    (bound : (state.readReg64 .x4).toNat < 2 ^ 59) :
    (executeFragment (program base) state sizeComparison).pstate.c =
      decide (8 + 8 * (state.readReg64 .x4).toNat ≤ (state.readReg64 .x6).toNat) := by
  simp (config := {decide := true}) [executeFragment, sizeComparison, Arm64.Program.evalInst,
    Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, leftShift3,
    Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result, Crypto.ARM64.Imported.carry64_sub_ge,
    scratch_size_word _ bound]

@[local simp] private theorem flags_preserve_nonvolatile (state : Arm64.State) (flags : Arm64.PState) :
    nonvolatile (state.setPState flags) = nonvolatile state := by
  cases state
  rfl

@[local simp] private theorem flags_preserve_stack (state : Arm64.State) (flags : Arm64.PState) :
    (state.setPState flags).sp = state.sp := by
  cases state
  rfl

theorem sizeComparison_frame (base : Addr) (state : Arm64.State) :
    let compared := executeFragment (program base) state sizeComparison
    compared.sp = state.sp ∧ nonvolatile compared = nonvolatile state := by
  simp (config := {decide := true}) [executeFragment, sizeComparison, Arm64.Program.evalInst,
    Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x7]

set_option maxRecDepth 16384 in
/-- The actual measure capacity calculation branches to the insufficient-scratch
return exactly when the available size is below the required lengths table. -/
theorem measure_capacity_check {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x258) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (bound : (state.readReg64 .x4).toNat < 2 ^ 59) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.status = .Running ∧
      after.sp = state.sp ∧ nonvolatile after = nonvolatile state ∧
      after.pc = (if (state.readReg64 .x6).toNat < 8 + 8 * (state.readReg64 .x4).toNat
        then base + 0x338 else base + 0x268) ∧ KeepsRegs [2, 3, 4, 5, 30] state after := by
  let compared := executeFragment (program base) state sizeComparison
  have ⟨steps, memory, status, next⟩ := CheckedFragment.executes sizeComparison_checked pc loaded running
  have branch := step_loaded (base := base) (state := compared) (offset := 0x264)
    (instruction := .bCond .CC 0xd4)
    (by decide) (by decide +kernel) next (memory.symm ▸ loaded) status
  let after := (program base).evalInst (.bCond .CC 0xd4) compared
  have carry : compared.pstate.c =
      decide (8 + 8 * (state.readReg64 .x4).toNat ≤ (state.readReg64 .x6).toNat) :=
    sizeComparison_carry base state bound
  have ⟨stack, registers⟩ := sizeComparison_frame base state
  have retained : KeepsRegs [2, 3, 4, 5, 30] state compared := by
    intro r kept
    simp at kept
    rcases kept with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [compared, executeFragment, sizeComparison,
        Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
        Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x7]
  refine ⟨after, steps_then steps (.step branch (.refl _)), ?_⟩
  unfold after Arm64.Program.evalInst Arm64.execInstWithSvc
  simp only [Arm64.ConditionHolds, carry, not_decide_eq_true, Nat.not_le]
  split
  · have observed : (compared.setPC (compared.pc + 0xd4)).mem = compared.mem ∧
        (compared.setPC (compared.pc + 0xd4)).status = compared.status ∧
        (compared.setPC (compared.pc + 0xd4)).sp = compared.sp ∧
        nonvolatile (compared.setPC (compared.pc + 0xd4)) = nonvolatile compared ∧
        (compared.setPC (compared.pc + 0xd4)).pc = compared.pc + 0xd4 := by
      cases compared
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hMem, hRun, hStack, hRegs, hPC⟩ := observed
    refine ⟨hMem.trans memory, hRun.trans status, hStack.trans stack, hRegs.trans registers, ?_, ?_⟩
    · rw [hPC, next, BitVec.add_assoc]
      rfl
    · exact retained
  · have observed : compared.advancePC.mem = compared.mem ∧
        compared.advancePC.status = compared.status ∧ compared.advancePC.sp = compared.sp ∧
        nonvolatile compared.advancePC = nonvolatile compared ∧ compared.advancePC.pc = compared.pc + 4 := by
      cases compared
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hMem, hRun, hStack, hRegs, hPC⟩ := observed
    refine ⟨hMem.trans memory, hRun.trans status, hStack.trans stack, hRegs.trans registers, ?_, ?_⟩
    · rw [hPC, next, BitVec.add_assoc]
      rfl
    · exact retained

set_option maxRecDepth 16384 in
/-- The successful capacity check leads to the two instructions initializing
the scratch slots base and the descending record cursor. -/
theorem measure_initialize_cursor {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x268)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.pc = base + 0x270 ∧
      after.status = .Running ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      nonvolatile after = nonvolatile state ∧
      after.regs = ((state.writeReg64 .x6 (state.readReg64 .x2 + 8)).writeReg64 .x7
        (state.readReg64 .x4)).regs := by
  let scratch := (state.writeReg64 .x6 (state.readReg64 .x2 + 8)).advancePC
  let after := (scratch.writeReg64 .x7 (state.readReg64 .x4)).advancePC
  have first : Arm64.Step (program base) state scratch := by
    have decode : imageInstruction 0x268 = some (.addSubImm .W64 .ADD .x6 .x2 8 false) := by decide +kernel
    have actual := step_loaded (offset := 0x268) (by decide) decode pc loaded running
    simpa [scratch, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result] using actual
  have next : scratch.pc = base + 0x26c := by simp [scratch, pc, BitVec.add_assoc]
  have count : scratch.readReg64 .x4 = state.readReg64 .x4 := by
    simp (config := {decide := true}) [scratch, Arm64.Reg.x4, Arm64.Reg.x6]
  have second : Arm64.Step (program base) scratch after := by
    have decode : imageInstruction 0x26c = some (.logicalShift .W64 .ORR .x7 .xzr .x4 .LSL 0) := by
      decide +kernel
    have actual := step_loaded (offset := 0x26c) (by decide) decode next (by exact loaded) (by exact running)
    simpa [after, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, count] using actual
  refine ⟨after, .step first (.step second (.refl _)), ?_, running, rfl, rfl, ?_, rfl⟩
  · simp [after, next, BitVec.add_assoc]
  · simp (config := {decide := true}) [after, scratch, Arm64.Reg.x6, Arm64.Reg.x7]

end Rlp.ARM64
