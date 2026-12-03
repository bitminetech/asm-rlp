import RlpProofs.ARM64.Layout
import Proofs.ARM64.ImportedInstructionLocality

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Baseline

/-- The RLP image also uses conditional selects, variable shifts, local calls
and padding. These instructions access registers only. -/
private inductive Additional : Arm64.Instr → Prop where
  | select : Additional (.condSelect w op dst lhs rhs cc)
  | data2 : Additional (.dataProc2 w op dst lhs rhs)
  | call : Additional (.bl offset)
  | nop : Additional .nop

private theorem register_op_setMem {inst : Arm64.Instr} (extra : Additional inst)
    (s : Arm64.State) (m : Arm64.Memory) :
    Arm64.execInstWithSvc Arm64.noSyscalls inst (s.setMem m) =
      (Arm64.execInstWithSvc Arm64.noSyscalls inst s).setMem m := by
  cases extra
  all_goals
    simp only [Arm64.execInstWithSvc, Arm64.execCondSelect, Arm64.execDataProc2,
      show ∀ w r, (s.setMem m).readReg w r = s.readReg w r by intro w r; cases w <;> cases r <;> rfl,
      show (s.setMem m).pstate = s.pstate from rfl, show (s.setMem m).pc = s.pc from rfl,
      locality_writeReg_setMem, locality_writeReg64_setMem, locality_advance_setMem,
      show ∀ (q : Arm64.State) (pc : Addr), (q.setMem m).setPC pc = (q.setPC pc).setMem m by
        intros; rfl]

private theorem class_supported (inst : Arm64.Instr) (allowed : instructionClass inst = true) :
    permittedInstruction inst = true ∨ Additional inst := by
  cases inst <;> first
    | exact Or.inl rfl
    | exact Or.inr .select
    | exact Or.inr .data2
    | exact Or.inr .call
    | exact Or.inr .nop
    | exact Bool.noConfusion allowed

/-- Every instruction in the linked RLP class computes the same registers and
borrowed bytes after a change outside its fetch and data footprint. -/
theorem instruction_locality {P : Addr → Prop} {inst : Arm64.Instr} {s t : Arm64.State}
    (allowed : instructionClass inst = true) (cpu : CPUState s = CPUState t)
    (cells : SameCellsOn P s.mem t.mem) (touch : ProtectedAccesses P inst s) :
    let step := Arm64.execInstWithSvc Arm64.noSyscalls inst
    CPUState (step s) = CPUState (step t) ∧ SameCellsOn P (step s).mem (step t).mem := by
  dsimp only
  obtain hi | hi := class_supported inst allowed
  · have h := permitted_memory_locality P inst hi s t.mem cells touch
    rw [← locality_state_of_CPU s t cpu] at h
    exact h
  · let step := Arm64.execInstWithSvc Arm64.noSyscalls inst
    have unchanged : (step s).mem = s.mem := by
      simpa using congrArg Arm64.State.mem (register_op_setMem hi s s.mem)
    have h := locality_of_readonly P s t.mem cells step (register_op_setMem hi s t.mem) unchanged
    rw [← locality_state_of_CPU s t cpu] at h
    exact h

private theorem fetch_local {P : Addr → Prop} {s t : Arm64.State} (prog : Arm64.Program)
    (cpu : CPUState s = CPUState t) (cells : SameCellsOn P s.mem t.mem)
    (range : ∀ i, i < 4 → P (s.pc + BitVec.ofNat 64 i)) :
    prog.fetchMem s.mem s.pc = prog.fetchMem t.mem t.pc := by
  have raw := congrArg Arm64.State.pc cpu
  change s.pc = t.pc at raw
  have four : CellsOnRange s.mem t.mem s.pc 4 := fun i h => cells _ (range i h)
  have readable := canExec_cells_eq s.mem t.mem s.pc 4 four
  have word := readSized_cells_eq s.mem t.mem s.pc .W32 false four
  unfold Arm64.Program.fetchMem
  rw [← raw, readable]
  have same : s.mem.read32 s.pc = t.mem.read32 s.pc := by
    apply BitVec.eq_of_toNat_eq
    change (s.mem.read32 s.pc).setWidth 64 = (t.mem.read32 s.pc).setWidth 64 at word
    simpa only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using congrArg BitVec.toNat word
  rw [same]

private theorem observation_local {s t : Arm64.State} (inst : Arm64.Instr)
    (cpu : CPUState s = CPUState t) : observation inst s = observation inst t := by
  rw [locality_state_of_CPU s t cpu]
  unfold observation
  have access : dataAccesses inst (s.setMem t.mem) = dataAccesses inst s := by
    cases inst <;> simp [dataAccesses]
  rw [access]
  have ht : timingInputs inst (s.setMem t.mem) = timingInputs inst s := by
    unfold timingInputs
    split <;> rfl
  rw [ht]
  rfl

/-- A retired instruction whose instruction word and every data access lie in
the borrowed footprint. Both directions of a store pair are accounted for. -/
structure ProtectedRetirement (P : Addr → Prop) (base : Addr) (s : Arm64.State)
    (inst : Arm64.Instr) (next : Arm64.State) : Prop where
  retired : retire (program base) s = some (inst,next)
  classOK : instructionClass inst = true
  fetch : ∀ i, i < 4 → P (s.pc + BitVec.ofNat 64 i)
  data : ProtectedAccesses P inst s
  origin : ∃ offset, offset < 2 ^ 64 ∧ s.pc = base + BitVec.ofNat 64 offset ∧
    imageInstruction offset = some inst

theorem ProtectedRetirement.of_step {P : Addr → Prop} {base : Addr} {s t : Arm64.State}
    {inst : Arm64.Instr} {off : Nat} (small : off < 2^64) (word : imageInstruction off = some inst)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (after : t.status = .Running) (step : Arm64.Step (program base) s t)
    (allowed : instructionClass inst = true) (fetch : ∀ i, i < 4 → P (s.pc + BitVec.ofNat 64 i))
    (data : ProtectedAccesses P inst s) : ProtectedRetirement P base s inst t := by
  have fetched := fetch_loaded small word pc loaded
  have same : (program base).evalInst inst s = t := by
    cases step with
    | exec _ other => rw [Option.some.inj (fetched.symm.trans other)]
    | halt_unmapped _ none _ => simp [none] at fetched
    | extern _ hooked _ _ => simp [program_no_hooks] at hooked
    | extern_fault _ hooked _ => simp [program_no_hooks] at hooked
  exact ⟨by simp [retire, running, fetched, same, after], allowed, fetch, data, ⟨off, small, pc, word⟩⟩

private theorem resume_agrees {P : Addr → Prop} {s t : Arm64.State}
    {extend : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory} (tick : Nat)
    (preserves : Crypto.Baseline.Preserves P extend)
    (cpu : CPUState s = CPUState t) (cells : SameCellsOn P s.mem t.mem) :
    CPUState s = CPUState (resume (extend tick) t) ∧
      SameCellsOn P s.mem (resume (extend tick) t).mem := by
  refine ⟨cpu.trans (by rfl), ?_⟩
  intro addr inside
  exact (cells addr inside).trans (resume_cell_eq (preserves tick _ addr inside)).symm

private theorem eval_local (base : Addr) (inst : Arm64.Instr) (s : Arm64.State)
    (ok : instructionClass inst = true) :
    (program base).evalInst inst s = Arm64.execInstWithSvc Arm64.noSyscalls inst s := by
  obtain allowed | extra := class_supported inst ok
  · exact evalInst_permitted base inst allowed s
  · cases extra <;> rfl

private theorem ProtectedRetirement.congr {P : Addr → Prop} {base : Addr} {s t next : Arm64.State}
    {inst : Arm64.Instr} (one : ProtectedRetirement P base s inst next)
    (cpu : CPUState s = CPUState t) (cells : SameCellsOn P s.mem t.mem) :
    ∃ other, retire (program base) t = some (inst,other) ∧
      CPUState next = CPUState other ∧ SameCellsOn P next.mem other.mem ∧
      observation inst s = observation inst t := by
  obtain ⟨decoded,_,live⟩ := retire_sound one.retired
  have equation := one.retired
  unfold retire at equation
  split at equation <;> try contradiction
  next active =>
    simp only [decoded, Bind.bind, Option.bind] at equation
    split at equation <;> try contradiction
    cases equation
    have actual : (program base).fetchMem t.mem t.pc = some inst :=
      (fetch_local (program base) cpu cells one.fetch).symm.trans decoded
    have ⟨afterCpu,afterCells⟩ := instruction_locality one.classOK cpu cells one.data
    rw [← eval_local base inst s one.classOK, ← eval_local base inst t one.classOK] at afterCpu afterCells
    have otherLive := congrArg Arm64.State.status cpu
    have afterLive := congrArg Arm64.State.status afterCpu
    let out := (program base).evalInst inst t
    change s.status = t.status at otherLive
    change ((program base).evalInst inst s).status = out.status at afterLive
    have valid : ((program base).evalInst inst t).status = .Running := afterLive.symm.trans live
    exact ⟨out, by simp [retire, otherLive.symm.trans active, actual, out, valid],
      afterCpu, afterCells, observation_local inst cpu⟩

/-- A serial path includes the control decision at every return instruction,
so an internal callee return cannot end the top-level execution. -/
inductive ProtectedPath (P : Addr → Prop) (base ret : Addr) :
    Arm64.State → List Event → Arm64.State → Prop where
  | finish (one : ProtectedRetirement P base s inst next)
      (done : returnsTo inst next ret = true) : ProtectedPath P base ret s [observation inst s] next
  | more (one : ProtectedRetirement P base s inst next)
      (go : returnsTo inst next ret = false) (tail : ProtectedPath P base ret next trace final) :
      ProtectedPath P base ret s (observation inst s :: trace) final

private theorem returns_agree (inst : Arm64.Instr) (ret : Addr) {s t : Arm64.State}
    (cpu : CPUState s = CPUState t) : returnsTo inst s ret = returnsTo inst t ret := by
  have pc := congrArg Arm64.State.pc cpu
  change s.pc = t.pc at pc
  unfold returnsTo
  split <;> simp [pc]

/-- Every schedule preserving the borrowed bytes reproduces this terminating
serial execution, with the same addresses, timing operands and final registers. -/
theorem ProtectedPath.scheduled {P : Addr → Prop} {base ret : Addr} {s final : Arm64.State}
    {trace : List Event} (path : ProtectedPath P base ret s trace final)
    {extend : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserves : Crypto.Baseline.Preserves P extend) (tick fuel : Nat)
    (budget : trace.length ≤ fuel) (other : Arm64.State)
    (cpu : CPUState s = CPUState other) (cells : SameCellsOn P s.mem other.mem) :
    ∃ out, runScheduled (program base) ret extend fuel tick other = some (out,trace) ∧
      CPUState final = CPUState out ∧ SameCellsOn P final.mem out.mem := by
  induction path generalizing tick fuel other with
  | @finish s inst next one done =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      obtain ⟨same, unchanged⟩ := resume_agrees tick preserves cpu cells
      obtain ⟨out, step, kept, bytes, event⟩ := one.congr same unchanged
      have finish := (returns_agree inst ret kept).symm.trans done
      exact ⟨out, by simp [runScheduled, step, finish, event], kept,bytes⟩
  | @more s inst next trace final one go tail ih =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      obtain ⟨same, unchanged⟩ := resume_agrees tick preserves cpu cells
      obtain ⟨after, step, kept, bytes, event⟩ := one.congr same unchanged
      have more := (returns_agree inst ret kept).symm.trans go
      obtain ⟨out, rest, regs, memory⟩ := ih (tick+1) fuel (by simpa using budget) after kept bytes
      exact ⟨out, by simp [runScheduled, step, more, rest, event], regs, memory⟩

end Rlp.ARM64
