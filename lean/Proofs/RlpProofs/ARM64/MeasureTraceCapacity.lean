import RlpProofs.ARM64.MeasurePath
import RlpProofs.ARM64.Capacity

namespace Rlp.ARM64

open Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- The capacity comparison and its conditional branch retire four register
instructions. The trace exposes the exact successor used by both outcomes. -/
theorem measure_capacity_trace {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x258) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (bound : (state.readReg64 .x4).toNat < 2 ^ 59)
    (code : CodeProtected P base) :
    ∃ after trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 4 ∧
      after.mem = state.mem ∧ after.status = .Running ∧ after.sp = state.sp ∧
      nonvolatile after = nonvolatile state ∧ after.vregs = state.vregs ∧
      after.pc = (if (state.readReg64 .x6).toNat < 8 + 8 * (state.readReg64 .x4).toNat
        then base + 0x338 else base + 0x268) ∧
      (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
      trace = [measureEvent (base + 0x258) state.sp, measureEvent (base + 0x25c) state.sp,
        measureEvent (base + 0x260) state.sp, measureEvent (base + 0x264) state.sp] ∧
      KeepsRegs [2, 3, 4, 5, 30] state after := by
  let compared := executeFragment (program base) state sizeComparison
  have inside : 0x258 + 4 * sizeComparison.length ≤ imageBytes := by decide
  have admitted : ∀ inst ∈ sizeComparison, instructionClass inst = true ∧
      (∀ s, dataAccesses inst s = []) ∧ (∀ s, returnsTo inst s ret = false) := by
    intro inst member
    simp only [sizeComparison, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨events, head, length, noAccess, observed⟩ :=
    sizeComparison_checked.trace (ret := ret) inside admitted pc loaded running code
  obtain ⟨_, memory, status, next⟩ := sizeComparison_checked.executes pc loaded running
  have atBranch : compared.pc = base + BitVec.ofNat 64 0x264 := next
  let jump : Arm64.Instr := .bCond .CC 0xd4
  let after := (program base).evalInst jump compared
  have branch : imageInstruction 0x264 = some jump := by decide +kernel
  have one := step_loaded (offset := 0x264) (by decide) branch atBranch (memory.symm ▸ loaded) status
  have unchanged : after.mem = compared.mem ∧ after.status = compared.status ∧ after.sp = compared.sp ∧
      nonvolatile after = nonvolatile compared ∧ after.vregs = compared.vregs := by
    have eval : after = if Arm64.ConditionHolds .CC compared.pstate
      then compared.setPC (compared.pc + 0xd4) else compared.advancePC := rfl
    rw [eval]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have check := ProtectedRetirement.of_step (by decide) branch atBranch (memory.symm ▸ loaded) status
    (unchanged.2.1.trans status) one (by rfl) (fetch_protected code (by decide) atBranch)
    (by simp [ProtectedAccesses, dataAccesses, jump])
  refine ⟨after, events ++ [observation jump compared],
    head.append (.next check rfl (.empty _)), by simp [length, sizeComparison], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact unchanged.1.trans memory
  · exact unchanged.2.1.trans status
  · exact unchanged.2.2.1.trans (sizeComparison_frame base state).1
  · exact unchanged.2.2.2.1.trans (sizeComparison_frame base state).2
  · exact unchanged.2.2.2.2
  · have carry : compared.pstate.c =
        decide (8 + 8 * (state.readReg64 .x4).toNat ≤ (state.readReg64 .x6).toNat) :=
      sizeComparison_carry base state bound
    unfold after jump Arm64.Program.evalInst Arm64.execInstWithSvc
    simp only [Arm64.ConditionHolds, carry, not_decide_eq_true, Nat.not_le]
    split <;> simp [Arm64.State.setPC, Arm64.State.advancePC, atBranch, BitVec.add_assoc]
  · intro event member
    rcases List.mem_append.mp member with prior | last
    · exact noAccess event prior
    · have eq := List.mem_singleton.mp last
      subst event
      exact ⟨rfl, rfl⟩

  · have first : state.pc = base + 0x258 := pc
    let one := (program base).evalInst (.bitfield .W64 .UBFM .x7 .x4 61 60) state
    let two := (program base).evalInst (.addSubImm .W64 .ADD .x7 .x7 8 false) one
    have linear1 (s : Arm64.State) :
        ((program base).evalInst (.bitfield .W64 .UBFM .x7 .x4 61 60) s).pc = s.pc + 4 := by
      cases s
      rfl
    have linear2 (s : Arm64.State) :
        ((program base).evalInst (.addSubImm .W64 .ADD .x7 .x7 8 false) s).pc = s.pc + 4 := by
      cases s
      rfl
    have second : one.pc = base + 0x25c := by
      rw [show one.pc = state.pc + 4 from linear1 state, first, BitVec.add_assoc]
      rfl
    have third : two.pc = base + 0x260 := by
      rw [show two.pc = one.pc + 4 from linear2 one, second, BitVec.add_assoc]
      rfl
    have fourth : compared.pc = base + 0x264 := atBranch
    rw [observed]
    change [measureEvent state.pc state.sp, measureEvent one.pc state.sp,
      measureEvent two.pc state.sp, measureEvent compared.pc state.sp] = _
    rw [first, second, third, fourth]

  · have stable : after.regs = compared.regs := by
      change (if Arm64.ConditionHolds .CC compared.pstate then compared.setPC (compared.pc + 0xd4)
        else compared.advancePC).regs = compared.regs
      split <;> rfl
    have comparedKeeps : KeepsRegs [2, 3, 4, 5, 30] state compared := by
      intro r kept
      simp at kept
      rcases kept with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) [compared, executeFragment, sizeComparison,
          Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
          Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x7]
    exact comparedKeeps.trans (KeepsRegs.of_regfile stable)

end Rlp.ARM64
