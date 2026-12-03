import RlpProofs.ARM64.DecodeExit
import RlpProofs.ARM64.Fragment

namespace Rlp.ARM64

open Rlp.Baseline (Event)

/-- A protected prefix records one event for each architecturally retired
instruction. No instruction in the prefix returns to the original caller. -/
inductive ProtectedPrefix (footprint : Addr → Prop) (base ret : Addr) :
    Arm64.State → List Event → Arm64.State → Prop where
  | empty (state : Arm64.State) : ProtectedPrefix footprint base ret state [] state
  | next (one : ProtectedRetirement footprint base state inst mid)
      (continues : returnsTo inst mid ret = false)
      (rest : ProtectedPrefix footprint base ret mid trace final) :
      ProtectedPrefix footprint base ret state (observation inst state :: trace) final

theorem ProtectedPrefix.append {P : Addr → Prop} {base ret : Addr} {s u t : Arm64.State}
    {first rest : List Event} (head : ProtectedPrefix P base ret s first u)
    (tail : ProtectedPrefix P base ret u rest t) :
    ProtectedPrefix P base ret s (first ++ rest) t := by
  induction head with
  | empty => exact tail
  | next one continues _ ih => exact .next one continues (ih tail)

theorem ProtectedPrefix.close {P : Addr → Prop} {base ret : Addr} {s u t : Arm64.State}
    {first rest : List Event} (head : ProtectedPrefix P base ret s first u)
    (tail : ProtectedPath P base ret u rest t) :
    ProtectedPath P base ret s (first ++ rest) t := by
  induction head with
  | empty => exact tail
  | next one continues _ ih => exact .more one continues (ih tail)

open Crypto.ARM64.Imported

/-- A register-only fragment can be lifted to the counted path directly.
Its instructions always continue and its observations have no data access. -/
theorem CheckedFragment.trace {P : Addr → Prop} {base ret : Addr} {state : Arm64.State}
    {offset : Nat} {instructions : List Arm64.Instr}
    (fragment : CheckedFragment offset instructions)
    (inImage : offset + 4 * instructions.length ≤ imageBytes)
    (admitted : ∀ inst ∈ instructions, instructionClass inst = true ∧
      (∀ s, dataAccesses inst s = []) ∧ (∀ s, returnsTo inst s ret = false))
    (pc : state.pc = base + BitVec.ofNat 64 offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running)
    (code : CodeProtected P base) :
    let after := executeFragment (program base) state instructions
    ∃ events, ProtectedPrefix P base ret state events after ∧ events.length = instructions.length ∧
      (∀ event ∈ events, event.reads = [] ∧ event.writes = []) := by
  induction fragment generalizing state with
  | done offset =>
    exact ⟨[], .empty _, rfl, by simp⟩
  | @next offset instruction rest bound decoded linear more ih =>
    let mid := (program base).evalInst instruction state
    obtain ⟨advanced, mem, status⟩ := linear (program base) state
    have atNext : mid.pc = base + BitVec.ofNat 64 (offset + 4) := by
      rw [show mid.pc = state.pc + 4 from advanced, pc, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have ⟨classOK, registerOnly, continues⟩ := admitted instruction List.mem_cons_self
    have first := step_loaded bound decoded pc loaded running
    have checked := ProtectedRetirement.of_step bound decoded pc loaded running
      (status.trans running) first classOK (fetch_protected code (by simp at inImage; omega) pc)
      (by simp [ProtectedAccesses, registerOnly])
    have restInside : offset + 4 + 4 * rest.length ≤ imageBytes := by
      simp only [List.length_cons] at inImage
      omega
    obtain ⟨trace, tail, length, noAccess⟩ := ih restInside
      (fun inst member => admitted inst (List.mem_cons_of_mem _ member)) atNext (mem.symm ▸ loaded)
      (status.trans running)
    refine ⟨observation instruction state :: trace, .next checked (continues mid) tail,
      by simp only [List.length_cons, length], ?_⟩
    intro event member
    rcases List.mem_cons.mp member with rfl | inside
    · simp [observation, registerOnly]
    · exact noAccess event inside

end Rlp.ARM64
