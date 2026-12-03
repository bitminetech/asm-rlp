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

theorem ProtectedPrefix.steps {P : Addr → Prop} {base ret : Addr} {s t : Arm64.State}
    {trace : List Event} (path : ProtectedPrefix P base ret s trace t) :
    Arm64.Steps (program base) s t := by
  induction path with
  | empty => exact .refl _
  | next one _ _ ih => exact .step (retire_sound one.retired).2.1 ih

theorem ProtectedPrefix.close {P : Addr → Prop} {base ret : Addr} {s u t : Arm64.State}
    {first rest : List Event} (head : ProtectedPrefix P base ret s first u)
    (tail : ProtectedPath P base ret u rest t) :
    ProtectedPath P base ret s (first ++ rest) t := by
  induction head with
  | empty => exact tail
  | next one continues _ ih => exact .more one continues (ih tail)


open Crypto.ARM64.Imported

def measureByteRange (start : Addr) (bytes : Nat) : List Addr :=
  (List.range bytes).map fun lane => start + BitVec.ofNat 64 lane

/-- Measure header and capacity events, whose observation has fixed fetch
width and no architecture-specific value-sensitive timing operand. -/
def measureEvent (pc sp : Addr) (reads : List Addr := []) : Event :=
  { pc, sp, reads, fetched := measureByteRange pc 4, writes := [], timingInputs := [] }

def fragmentObservations (prog : Arm64.Program) (s : Arm64.State) : List Arm64.Instr → List Event
  | [] => []
  | i :: rest => observation i s :: fragmentObservations prog (prog.evalInst i s) rest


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
      (∀ event ∈ events, event.reads = [] ∧ event.writes = []) ∧
      events = fragmentObservations (program base) state instructions := by
  induction fragment generalizing state with
  | done offset =>
    exact ⟨[], .empty _, rfl, by simp, rfl⟩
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
    obtain ⟨trace, tail, length, noAccess, observed⟩ := ih restInside
      (fun inst member => admitted inst (List.mem_cons_of_mem _ member)) atNext (mem.symm ▸ loaded)
      (status.trans running)
    refine ⟨observation instruction state :: trace, .next checked (continues mid) tail,
      by simp only [List.length_cons, length], ?_, ?_⟩
    · intro event member
      rcases List.mem_cons.mp member with rfl | inside
      · simp [observation, registerOnly]
      · exact noAccess event inside
    · simp only [fragmentObservations, observed, mid]

/-- The identity schedule follows the protected serial path exactly,
including memory outside the borrowed footprint. -/
theorem ProtectedPath.identity {P : Addr → Prop} {base ret : Addr} {s final : Arm64.State}
    {trace : List Event} (path : ProtectedPath P base ret s trace final)
    (tick fuel : Nat) (budget : trace.length ≤ fuel) :
    runScheduled (program base) ret (fun _ m => m) fuel tick s = some (final, trace) := by
  induction path generalizing tick fuel with
  | finish one done =>
    cases fuel with
    | zero => simp at budget
    | succ fuel => simp [runScheduled, show resume (fun m => m) _ = _ from resume_identity _,
        one.retired, done]
  | more one continues _ ih =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      have tail := ih (tick + 1) fuel (by simpa using budget)
      simp [runScheduled, show resume (fun m => m) _ = _ from resume_identity _,
        one.retired, continues, tail]

end Rlp.ARM64
