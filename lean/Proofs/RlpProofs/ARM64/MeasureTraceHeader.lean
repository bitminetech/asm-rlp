import RlpProofs.ARM64.MeasurePath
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
      (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) := by
  have inside : site.offset + 4 * site.instructions.length ≤ imageBytes := by
    cases site <;> decide
  have admitted : ∀ inst ∈ site.instructions, instructionClass inst = true ∧
      (∀ s, dataAccesses inst s = []) ∧ (∀ s, returnsTo inst s ret = false) := by
    intro inst member
    simp only [HeaderSite.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨trace, path, length, noAccess, _⟩ :=
    site.checked.trace (ret := ret) inside admitted pc loaded running code
  exact ⟨trace, path, length, noAccess⟩

end Rlp.ARM64
