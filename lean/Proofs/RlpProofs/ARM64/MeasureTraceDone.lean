import RlpProofs.ARM64.MeasureTraceReturn
import RlpProofs.ARM64.MeasureTraceModel

namespace Rlp.ARM64

open Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
/-- The final zero test and caller return retire exactly three protected
instructions and have no data-memory traffic. -/
theorem measure_done_trace {P : Addr → Prop} {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x270) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (done : state.readReg64 .x7 = 0#64) :
    ∃ final trace, ProtectedPath P base (state.readReg64 .x30) state trace final ∧
      trace.length = 3 ∧ final.status = .Running ∧ final.pc = state.readReg64 .x30 ∧
      final.readReg64 .x0 = 0#64 ∧ final.mem = state.mem ∧ final.sp = state.sp ∧
      nonvolatile final = nonvolatile state ∧ final.vregs = state.vregs ∧
      (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
      trace = [measureSiteEvent base state.sp 0x270, measureSiteEvent base state.sp 0x330,
        measureSiteEvent base state.sp 0x334] := by
  let atExit := state.setPC (base + 0x330)
  have decoded : imageInstruction 0x270 = some (.cbz .W64 false .x7 0xc0) := by decide +kernel
  have actual := step_loaded (offset := 0x270) (by decide) decoded pc loaded running
  have destination : state.pc + 0xc0#64 = base + 0x330 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have first : Arm64.Step (program base) state atExit := by
    simpa [atExit, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg,
      done, destination] using actual
  have checked := ProtectedRetirement.of_step (by decide) decoded pc loaded running
    (by exact running) first (by rfl) (fetch_protected code (by decide) pc)
    (by simp [ProtectedAccesses, dataAccesses])
  obtain ⟨final, rest, tail⟩ :=
    measure_return_trace .success (s := atExit) (base := base) rfl loaded running code
  refine ⟨final, _, .more checked rfl tail.path, by simp [tail.steps], tail.running, tail.pc,
    tail.code, tail.memory, tail.stack, tail.saved, tail.vectors, ?_, ?_⟩
  · intro event member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨rfl, rfl⟩
    · exact ⟨tail.reads _ rest, tail.writes _ rest⟩
  · rw [tail.observations]
    change measureEvent state.pc state.sp :: _ = _
    rw [pc]
    rfl

end Rlp.ARM64
