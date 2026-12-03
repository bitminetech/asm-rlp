import RlpProofs.ARM64.Fetch

namespace Rlp.ARM64

theorem steps_then {prog : Arm64.Program} {first middle final : Arm64.State}
    (firstSteps : Arm64.Steps prog first middle) (secondSteps : Arm64.Steps prog middle final) :
    Arm64.Steps prog first final := by
  induction firstSteps with
  | refl => exact secondSteps
  | step head _ ih => exact .step head (ih secondSteps)

/-- Register observations preserved across a machine fragment. -/
def KeepsRegs (indices : List (BitVec 5)) (before after : Arm64.State) : Prop :=
  ∀ index ∈ indices, after.readReg64 (.gpr index) = before.readReg64 (.gpr index)

theorem KeepsRegs.trans {indices : List (BitVec 5)} {before middle final : Arm64.State}
    (first : KeepsRegs indices before middle) (second : KeepsRegs indices middle final) :
    KeepsRegs indices before final :=
  fun index member => (second index member).trans (first index member)

theorem KeepsRegs.of_regfile {indices : List (BitVec 5)} {before after : Arm64.State}
    (same : after.regs = before.regs) : KeepsRegs indices before after := by
  intro index _
  simp [Arm64.State.readReg64, same]

theorem KeepsRegs.word_write {indices : List (BitVec 5)} {state : Arm64.State}
    (dst : BitVec 5) (value : Addr) (notKept : dst ∉ indices) :
    KeepsRegs indices state (state.writeReg64 (.gpr dst) value) := by
  intro index member
  by_cases zero : index = 31#5
  · subst index
    simp [Arm64.State.readReg64, Arm64.State.readReg]
  · have different : index ≠ dst := fun eq => notKept (eq ▸ member)
    simp [Crypto.ARM64.Imported.reg_write_gpr, zero, different]

/-- Values held fixed while computing and storing a record's measured length. -/
def measureRegs : List (BitVec 5) := [3, 5, 6, 7, 30]

def Linear (instruction : Arm64.Instr) : Prop :=
  ∀ (prog : Arm64.Program) (state : Arm64.State),
    let after := prog.evalInst instruction state
    after.pc = state.pc + 4 ∧ after.mem = state.mem ∧ after.status = state.status

inductive CheckedFragment : Nat → List Arm64.Instr → Prop where
  | done (offset) : CheckedFragment offset []
  | next {offset instruction rest}
      (bound : offset < 2 ^ 64)
      (decoded : imageInstruction offset = some instruction)
      (linear : Linear instruction)
      (more : CheckedFragment (offset + 4) rest) :
      CheckedFragment offset (instruction :: rest)

def executeFragment (prog : Arm64.Program) (state : Arm64.State) :
    List Arm64.Instr → Arm64.State
  | [] => state
  | instruction :: rest => executeFragment prog (prog.evalInst instruction state) rest

theorem CheckedFragment.executes {offset instructions base state}
    (fragment : CheckedFragment offset instructions)
    (pc : state.pc = base + BitVec.ofNat 64 offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running) :
    let after := executeFragment (program base) state instructions
    Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.status = .Running ∧
      after.pc = base + BitVec.ofNat 64 (offset + 4 * instructions.length) := by
  induction fragment generalizing state with
  | done offset =>
    exact ⟨.refl _, rfl, running, pc⟩
  | @next offset instruction rest bound decoded linear more ih =>
    have first := step_loaded bound decoded pc loaded running
    obtain ⟨nextPC, sameMemory, sameStatus⟩ := linear (program base) state
    have atNext : ((program base).evalInst instruction state).pc =
        base + BitVec.ofNat 64 (offset + 4) := by
      rw [nextPC, pc, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    obtain ⟨steps, memory, status, exit⟩ :=
      ih atNext (sameMemory.symm ▸ loaded) (sameStatus.trans running)
    refine ⟨.step first steps, memory.trans sameMemory, status, ?_⟩
    change (executeFragment (program base) ((program base).evalInst instruction state) rest).pc = _
    rw [exit, List.length_cons, show offset + 4 + 4 * rest.length = offset + 4 * (rest.length + 1) by omega]

end Rlp.ARM64
