import RlpProofs.ARM64.MeasureTraceModel
import RlpProofs.ARM64.MeasurePath

namespace Rlp.ARM64
open Crypto.ARM64.Imported

private def copyArg (dst src : Arm64.Reg) : Arm64.Instr :=
  .logicalShift .W64 .ORR dst .xzr src .LSL 0

def encodeSaveArguments : List Arm64.Instr :=
  [copyArg .x19 .x0, copyArg .x20 .x1, copyArg .x21 .x2, copyArg .x22 .x3]

private theorem copyArg_linear (dst src : Arm64.Reg) : Linear (copyArg dst src) := by
  intro prog state
  change _ ∧ _ ∧ _
  simp [copyArg, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalLogical,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]

set_option maxRecDepth 4096 in
private theorem encodeSaveArguments_checked : CheckedFragment 0x3a0 encodeSaveArguments := by
  exact .next (by decide) (by decide +kernel) (copyArg_linear _ _)
    (.next (by decide) (by decide +kernel) (copyArg_linear _ _)
      (.next (by decide) (by decide +kernel) (copyArg_linear _ _)
        (.next (by decide) (by decide +kernel) (copyArg_linear _ _) (.done _))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The four argument moves followed by the fetched BL enter the linked
measure leaf and set the real 0x3b4 continuation address in X30. -/
theorem encode_measure_link {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x3a0#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let saved := executeFragment (program base) s encodeSaveArguments
    let after := (saved.writeReg64 .x30 (base + 0x3b4#64)).setPC (base + 0x240#64)
    ∃ trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 5 ∧
      after.pc = base + 0x240#64 ∧ after.readReg64 .x30 = base + 0x3b4#64 ∧
      after.status = .Running ∧ after.mem = s.mem ∧
      trace = [measureEvent (base+0x3a0#64) s.sp, measureEvent (base+0x3a4#64) s.sp,
        measureEvent (base+0x3a8#64) s.sp, measureEvent (base+0x3ac#64) s.sp,
        measureEvent (base+0x3b0#64) s.sp] := by
  let saved := executeFragment (program base) s encodeSaveArguments
  let after := (saved.writeReg64 .x30 (base + 0x3b4#64)).setPC (base + 0x240#64)
  have setup := encodeSaveArguments_checked.executes pc mapped live
  obtain ⟨_, savedMem, active, atBranch⟩ := setup
  have allowed : ∀ inst ∈ encodeSaveArguments, instructionClass inst = true ∧
      (∀ s, dataAccesses inst s = []) ∧ (∀ s, returnsTo inst s ret = false) := by
    intro inst member
    simp only [encodeSaveArguments, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨prefixEvents, lead, count, _, events⟩ := encodeSaveArguments_checked.trace
    (ret := ret) (by rw [imageBytes_eq]; decide) allowed pc mapped live code
  have savedPC : saved.pc = base + BitVec.ofNat 64 0x3b0 := atBranch
  let call : Arm64.Instr := .bl (-0x170#64)
  have decoded : imageInstruction 0x3b0 = some call := by decide +kernel
  have step : Arm64.Step (program base) saved after := by
    have actual := step_loaded (state := saved) (by decide) decoded savedPC (savedMem.symm ▸ mapped) active
    change Arm64.Step (program base) saved
      ((saved.writeReg64 .x30 (saved.pc + 4#64)).setPC (saved.pc + (-0x170#64))) at actual
    have link : saved.pc + 4#64 = base + 0x3b4#64 := by rw [savedPC, BitVec.add_assoc]; rfl
    have dest : saved.pc + (-0x170#64) = base + 0x240#64 := by rw [savedPC, BitVec.add_assoc]; rfl
    rw [link, dest] at actual
    exact actual
  have one := ProtectedRetirement.of_step (by decide) decoded savedPC (savedMem.symm ▸ mapped) active
    (by exact active) step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) savedPC)
    (by simp [ProtectedAccesses, dataAccesses, call])
  refine ⟨_, lead.append (.next one rfl (.empty _)), by simp [count, encodeSaveArguments], rfl, ?_,
    active, savedMem, ?_⟩
  · change (saved.writeReg64 .x30 (base + 0x3b4#64)).readReg64 .x30 = _
    simp [Arm64.Reg.x30]
  · have fields : ∀ i ∈ encodeSaveArguments, ∀ q, dataAccesses i q = [] ∧ timingInputs i q = [] ∧
        ((program base).evalInst i q).sp = q.sp := by
      intro i h q
      simp only [encodeSaveArguments, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    have same := encodeSaveArguments_checked.scalar_observations fields pc
    have branchEvent : observation call saved = measureEvent (base+0x3b0#64) s.sp := by
      have savedSP : saved.sp = s.sp := rfl
      change measureEvent saved.pc saved.sp = _
      rw [savedPC, savedSP]
    rw [events, same, branchEvent]
    rfl

set_option maxRecDepth 8192 in
/-- The linked argument moves retain the caller's live ABI arguments and
copy each of them into the designated callee-saved register. -/
theorem encode_saved_arguments (base : Addr) (s : Arm64.State) :
    let next := executeFragment (program base) s encodeSaveArguments
    next.readReg64 .x0 = s.readReg64 .x0 ∧
    next.readReg64 .x1 = s.readReg64 .x1 ∧
    next.readReg64 .x2 = s.readReg64 .x2 ∧
    next.readReg64 .x3 = s.readReg64 .x3 ∧
    next.readReg64 .x19 = s.readReg64 .x0 ∧
    next.readReg64 .x20 = s.readReg64 .x1 ∧
    next.readReg64 .x21 = s.readReg64 .x2 ∧
    next.readReg64 .x22 = s.readReg64 .x3 ∧
    next.sp = s.sp ∧ next.mem = s.mem ∧ next.vregs = s.vregs ∧
    (∀ i : BitVec 5, i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 → i ≠ 22#5 →
      next.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (intro i n19 n20 n21 n22; by_cases zero : i = 31#5)
  all_goals simp (config := {decide := true}) [executeFragment, encodeSaveArguments, copyArg,
    Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.shiftVal,
    Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1,
    Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, *] <;> rfl

end Rlp.ARM64
