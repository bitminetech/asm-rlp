import RlpProofs.ARM64.MeasureTraceModel
import RlpProofs.ARM64.Header

namespace Rlp.ARM64

open Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
/-- Each length-header sequence is a seven-retirement protected prefix
with no data-memory traffic. -/
theorem measure_header_trace (site : HeaderSite) {P : Addr → Prop} {base ret : Addr}
    {state : Arm64.State} (pc : state.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running)
    (code : CodeProtected P base) :
    let after := executeFragment (program base) state site.instructions
    ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 7 ∧
      (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
      trace = measureClzEvents base state.sp site.offset (state.readReg64 site.source) := by
  have inside : site.offset + 4 * site.instructions.length ≤ imageBytes := by
    cases site <;> decide
  have admitted : ∀ inst ∈ site.instructions, instructionClass inst = true ∧
      (∀ s, dataAccesses inst s = []) ∧ (∀ s, returnsTo inst s ret = false) := by
    intro inst member
    simp only [HeaderSite.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨trace, path, length, noAccess, actual⟩ :=
    site.checked.trace (ret := ret) inside admitted pc loaded running code
  refine ⟨trace, path, length, noAccess, ?_⟩
  have restChecked : CheckedFragment (site.offset + 4) site.instructions.tail := by
    have full := site.checked
    cases site <;> cases full <;> assumption
  let clz : Arm64.Instr := .dataProc1 .W64 .CLZ .x14 site.source
  let mid := (program base).evalInst clz state
  have adv : mid.pc = state.pc + 4 := by cases state; rfl
  have stack : mid.sp = state.sp := by cases state; rfl
  have next : mid.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
    rw [adv, pc, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have safeInst : ∀ inst ∈ site.instructions.tail, ∀ s, dataAccesses inst s = [] ∧
      timingInputs inst s = [] ∧ ((program base).evalInst inst s).sp = s.sp := by
    intro inst member s
    simp only [HeaderSite.instructions, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  have tail := restChecked.scalar_observations safeInst next
  rw [actual]
  change observation clz state :: fragmentObservations (program base) mid site.instructions.tail = _
  rw [tail, stack]
  change {measureEvent state.pc state.sp with timingInputs := [state.readReg64 site.source]} ::
    scalarEvents base state.sp (site.offset+4) 6 = _
  rw [pc]
  rfl

end Rlp.ARM64
