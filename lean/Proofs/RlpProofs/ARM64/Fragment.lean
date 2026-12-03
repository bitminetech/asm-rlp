import RlpProofs.ARM64.Fetch

namespace Rlp.ARM64

theorem steps_then {prog : Arm64.Program} {first middle final : Arm64.State}
    (firstSteps : Arm64.Steps prog first middle) (secondSteps : Arm64.Steps prog middle final) :
    Arm64.Steps prog first final := by
  induction firstSteps with
  | refl => exact secondSteps
  | step head _ ih => exact .step head (ih secondSteps)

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
