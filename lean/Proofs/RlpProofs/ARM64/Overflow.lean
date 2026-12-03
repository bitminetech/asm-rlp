import RlpProofs.ARM64.Arithmetic
import RlpProofs.ARM64.MeasureTraceModel

namespace Rlp.ARM64

inductive CarrySite where
  | byteLength | childSum | listLength | sizeBuffer | encodeBuffer
  deriving DecidableEq

def CarrySite.offset : CarrySite → Nat
  | .byteLength => 0x2c4
  | .childSum => 0x2ec
  | .listLength => 0x320
  | .sizeBuffer => 0x370
  | .encodeBuffer => 0x3bc

def CarrySite.overflowOffset : CarrySite → Nat
  | .byteLength | .childSum | .listLength => 0x340
  | .sizeBuffer => 0x388
  | .encodeBuffer => 0x514

def CarrySite.destination : CarrySite → Arm64.Reg
  | .byteLength | .childSum | .listLength => .x13
  | .sizeBuffer => .x9
  | .encodeBuffer => .x10

def CarrySite.leftRegister : CarrySite → Arm64.Reg
  | .byteLength => .x14
  | .childSum | .listLength => .x13
  | .sizeBuffer | .encodeBuffer => .x9

def CarrySite.right (site : CarrySite) (state : Arm64.State) : BitVec 64 :=
  match site with
  | .byteLength => state.readReg64 .x11
  | .childSum | .listLength => state.readReg64 .x14
  | .sizeBuffer | .encodeBuffer => 24

private def CarrySite.addInstruction (site : CarrySite) : Arm64.Instr :=
  match site with
  | .byteLength => .addSubShift .W64 .ADDS site.destination site.leftRegister .x11 .LSL 0
  | .childSum | .listLength => .addSubShift .W64 .ADDS site.destination site.leftRegister .x14 .LSL 0
  | .sizeBuffer | .encodeBuffer => .addSubImm .W64 .ADDS site.destination site.leftRegister 24 false

private def CarrySite.displacement (site : CarrySite) : BitVec 64 :=
  BitVec.ofNat 64 (site.overflowOffset - (site.offset + 4))

private def CarrySite.branchInstruction (site : CarrySite) : Arm64.Instr :=
  .bCond .CS site.displacement

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem CarrySite.decoded (site : CarrySite) :
    imageInstruction site.offset = some site.addInstruction ∧
      imageInstruction (site.offset + 4) = some site.branchInstruction := by
  cases site <;> decide +kernel

private def CarrySite.alu (site : CarrySite) (state : Arm64.State) : BitVec 64 × Arm64.PState :=
  Arm64.AddWithCarry64 (state.readReg64 site.leftRegister) (site.right state) false

private def CarrySite.added (site : CarrySite) (state : Arm64.State) : Arm64.State :=
  ((state.writeReg64 site.destination (site.alu state).1).setPState (site.alu state).2).advancePC

private theorem CarrySite.addInstruction_exec (site : CarrySite) (base : Addr) (state : Arm64.State) :
    (program base).evalInst site.addInstruction state = site.added state := by
  cases site <;> simp [CarrySite.addInstruction, CarrySite.added, CarrySite.alu,
    CarrySite.destination, CarrySite.leftRegister, CarrySite.right,
    Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg]

private theorem CarrySite.branch_target (site : CarrySite) :
    BitVec.ofNat 64 (site.offset + 4) + site.displacement = BitVec.ofNat 64 site.overflowOffset := by
  cases site <;> decide

set_option maxRecDepth 16384 in
/-- Each live carry check yields the two protected retirements of its
recorded ADD and conditional branch, with no memory traffic. -/
theorem CarrySite.trace (site : CarrySite) {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    (pc : state.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running)
    (code : CodeProtected P base) :
    let after := (program base).evalInst site.branchInstruction (site.added state)
    ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
      (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
      trace = scalarEvents base state.sp site.offset 2 := by
  let added := site.added state
  let after := (program base).evalInst site.branchInstruction added
  have mem : added.mem = state.mem := by cases state; rfl
  have active : added.status = .Running := by
    exact (show added.status = state.status by cases state; rfl).trans running
  have next : added.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
    rw [show added.pc = state.pc + 4 by cases state; rfl, pc, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have first : Arm64.Step (program base) state added := by
    change Arm64.Step (program base) state (site.added state)
    rw [← site.addInstruction_exec base state]
    exact step_loaded (by cases site <;> decide) site.decoded.1 pc loaded running
  have second := step_loaded (by cases site <;> decide : site.offset + 4 < 2 ^ 64)
    site.decoded.2 next (mem.symm ▸ loaded) active
  have afterActive : after.status = .Running := by
    change (if Arm64.ConditionHolds .CS added.pstate then added.setPC (added.pc + site.displacement)
      else added.advancePC).status = .Running
    split <;> exact active
  have initial := ProtectedRetirement.of_step (by cases site <;> decide : site.offset < 2 ^ 64)
    site.decoded.1 pc loaded running active first
    (by cases site <;> rfl) (fetch_protected code (by cases site <;> decide) pc)
    (by cases site <;> simp [Crypto.ARM64.Imported.ProtectedAccesses, CarrySite.addInstruction,
      Crypto.ARM64.Imported.dataAccesses])
  have branch := ProtectedRetirement.of_step (by cases site <;> decide : site.offset + 4 < 2 ^ 64)
    site.decoded.2 next (mem.symm ▸ loaded) active afterActive second
    (by rfl) (fetch_protected code (by cases site <;> decide) next)
    (by simp [Crypto.ARM64.Imported.ProtectedAccesses, CarrySite.branchInstruction, Crypto.ARM64.Imported.dataAccesses])
  refine ⟨_, .next initial (by cases site <;> rfl) (.next branch rfl (.empty _)), rfl, ?_, ?_⟩
  · intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · cases site <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · have first : observation site.addInstruction state = measureEvent state.pc state.sp := by
      cases site <;> rfl
    have later : observation site.branchInstruction added = measureEvent added.pc state.sp := by
      cases site <;> rfl
    rw [first, later, pc, next]
    cases site <;> rfl


/-- Each overflow guard executes the recorded ADDS and conditional branch. The
decision comes from the live input registers and the real architectural carry
flag, and the two instructions preserve memory. -/
theorem CarrySite.step_with_vectors (site : CarrySite) {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧
      after.status = .Running ∧ after.sp = state.sp ∧ after.vregs = state.vregs ∧
      after.regs = (state.writeReg64 site.destination
        (state.readReg64 site.leftRegister + site.right state)).regs ∧
      after.pc = (if 2 ^ 64 ≤ (state.readReg64 site.leftRegister).toNat + (site.right state).toNat
        then base + BitVec.ofNat 64 site.overflowOffset else base + BitVec.ofNat 64 (site.offset + 8)) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
          (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
          trace = scalarEvents base state.sp site.offset 2) := by
  let added := site.added state
  have addedMemory : added.mem = state.mem := by cases state; rfl
  have addedStack : added.sp = state.sp := by cases site <;> cases state <;> rfl
  have addedRegs : added.regs = (state.writeReg64 site.destination
      (state.readReg64 site.leftRegister + site.right state)).regs := by
    have result := unsigned_add_result (state.readReg64 site.leftRegister) (site.right state)
    change ((state.writeReg64 site.destination (site.alu state).1).setPState (site.alu state).2).advancePC.regs = _
    change (site.alu state).1 = _ at result
    rw [result]
    cases state
    rfl
  have addedRunning : added.status = .Running := by
    have unchanged : added.status = state.status := by cases state; rfl
    exact unchanged.trans running
  have addedPC : added.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
    have advanced : added.pc = state.pc + 4 := by cases state; rfl
    rw [advanced, pc, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have first : Arm64.Step (program base) state added := by
    have bound : site.offset < 2 ^ 64 := by cases site <;> decide
    change Arm64.Step (program base) state (site.added state)
    rw [← site.addInstruction_exec base state]
    exact step_loaded bound site.decoded.1 pc loaded running
  have second := step_loaded (base := base) (state := added)
    (by cases site <;> decide : site.offset + 4 < 2 ^ 64) site.decoded.2 addedPC
    (addedMemory.symm ▸ loaded) addedRunning
  let after := (program base).evalInst site.branchInstruction added
  have carry : added.pstate.c =
      decide (2 ^ 64 ≤ (state.readReg64 site.leftRegister).toNat + (site.right state).toNat) :=
    unsigned_add_carry (state.readReg64 site.leftRegister) (site.right state)
  have physical : after.mem = state.mem ∧ after.status = .Running ∧ after.sp = state.sp ∧
      after.regs = (state.writeReg64 site.destination
        (state.readReg64 site.leftRegister + site.right state)).regs ∧
      after.pc = (if 2 ^ 64 ≤ (state.readReg64 site.leftRegister).toNat + (site.right state).toNat
        then base + BitVec.ofNat 64 site.overflowOffset else base + BitVec.ofNat 64 (site.offset + 8)) := by
    unfold after CarrySite.branchInstruction Arm64.Program.evalInst Arm64.execInstWithSvc
    simp only [Arm64.ConditionHolds, carry, decide_eq_true_eq]
    split
    · have relation :
          (added.setPC (added.pc + site.displacement)).mem = added.mem ∧
          (added.setPC (added.pc + site.displacement)).status = added.status ∧
          (added.setPC (added.pc + site.displacement)).sp = added.sp ∧
          (added.setPC (added.pc + site.displacement)).regs = added.regs ∧
          (added.setPC (added.pc + site.displacement)).pc = added.pc + site.displacement := by
        cases added
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨memory, status, stack, registers, next⟩ := relation
      refine ⟨memory.trans addedMemory, status.trans addedRunning, stack.trans addedStack,
        registers.trans addedRegs, ?_⟩
      rw [next, addedPC, BitVec.add_assoc, site.branch_target]
    · have relation : added.advancePC.mem = added.mem ∧ added.advancePC.status = added.status ∧
          added.advancePC.sp = added.sp ∧ added.advancePC.regs = added.regs ∧ added.advancePC.pc = added.pc + 4 := by
        cases added
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨memory, status, stack, registers, next⟩ := relation
      refine ⟨memory.trans addedMemory, status.trans addedRunning, stack.trans addedStack,
        registers.trans addedRegs, ?_⟩
      rw [next, addedPC, BitVec.add_assoc]
      change base + (BitVec.ofNat 64 (site.offset + 4) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add]

  have vectors : after.vregs = state.vregs := by
    have beforeBranch : added.vregs = state.vregs := by cases state; rfl
    have afterBranch : after.vregs = added.vregs := by
      change (if Arm64.ConditionHolds .CS added.pstate then added.setPC (added.pc + site.displacement)
        else added.advancePC).vregs = added.vregs
      split <;> cases added <;> rfl
    exact afterBranch.trans beforeBranch
  obtain ⟨memory, active, stack, regs, next⟩ := physical
  exact ⟨after, .step first (.step second (.refl _)), memory, active, stack, vectors, regs, next,
    fun {_ _} code => site.trace pc loaded running code⟩

/-- Each overflow guard executes the recorded ADDS and conditional branch. The
decision comes from the live input registers and the real architectural carry
flag, and the two instructions preserve memory. -/
theorem CarrySite.step (site : CarrySite) {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧
      after.status = .Running ∧ after.sp = state.sp ∧
      after.regs = (state.writeReg64 site.destination
        (state.readReg64 site.leftRegister + site.right state)).regs ∧
      after.pc = (if 2 ^ 64 ≤ (state.readReg64 site.leftRegister).toNat + (site.right state).toNat
        then base + BitVec.ofNat 64 site.overflowOffset else base + BitVec.ofNat 64 (site.offset + 8)) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
          (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
          trace = scalarEvents base state.sp site.offset 2) := by
  obtain ⟨after, path, memory, live, sp, _, regs, next, trace⟩ :=
    site.step_with_vectors pc loaded running
  exact ⟨after, path, memory, live, sp, regs, next, trace⟩

end Rlp.ARM64
