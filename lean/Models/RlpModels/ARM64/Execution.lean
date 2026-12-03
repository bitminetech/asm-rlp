import Arm64.Trusted.ISA.Semantics
import RlpModels.ARM64.Image

namespace Rlp.ARM64

abbrev Addr := BitVec 64

def Entry.address (entry : Entry) (base : Addr) : Addr :=
  base + BitVec.ofNat 64 entry.offset

def program (base : Addr) : Arm64.Program :=
  Arm64.Program.ofWords base imageWords.toList
    ([Entry.decode, .measure, .encodeSize, .encode].map fun entry =>
      (entry.symbol, entry.address base))
    Arm64.noSyscalls

/-- Each word in the linked image is recognized by the imported decoder. -/
theorem image_decodes : imageWords.toList.all (fun word => (Arm64.decode word).isSome) = true := by
  decide +kernel

/-- One successful fetch and retirement using the imported mapped-memory semantics. -/
def retire (prog : Arm64.Program) (state : Arm64.State) : Option (Arm64.Instr × Arm64.State) :=
  if state.status = .Running then do
    let instruction ← prog.fetchMem state.mem state.pc
    let after := prog.evalInst instruction state
    if after.status = .Running then some (instruction, after) else none
  else none

theorem retire_sound {prog : Arm64.Program} {state after : Arm64.State} {instruction : Arm64.Instr}
    (h : retire prog state = some (instruction, after)) :
    prog.fetchMem state.mem state.pc = some instruction ∧
      Arm64.Step prog state after ∧ after.status = .Running := by
  unfold retire at h
  split at h
  next running =>
    cases fetched : prog.fetchMem state.mem state.pc with
    | none => simp [fetched] at h
    | some decoded =>
      simp only [fetched, Bind.bind, Option.bind] at h
      split at h
      next afterRunning =>
        cases Option.some.inj h
        exact ⟨rfl, .exec running fetched, afterRunning⟩
      next => contradiction
  next => contradiction

/-- The fetch PC and original decoded instruction of a retired step. -/
abbrev InstructionEvent := Addr × Arm64.Instr

def returnsTo (instruction : Arm64.Instr) (after : Arm64.State) (returnAddress : Addr) : Bool :=
  match instruction with
  | .ret _ => after.pc == returnAddress
  | _ => false

/-- Stop at the first successful return to the entry caller. An internal return
from `rlp_measure` instead continues in the encode wrapper. -/
def runToReturn (prog : Arm64.Program) (returnAddress : Addr) :
    Nat → Arm64.State → Option (List InstructionEvent × Arm64.State)
  | 0, _ => none
  | fuel + 1, state => do
    let (instruction, after) ← retire prog state
    let event := (state.pc, instruction)
    if returnsTo instruction after returnAddress then
      some ([event], after)
    else
      let (events, final) ← runToReturn prog returnAddress fuel after
      some (event :: events, final)

/-- A successful evaluator result is an actual upstream execution ending at the
caller address in the running state. -/
theorem runToReturn_sound {prog : Arm64.Program} {returnAddress : Addr} {fuel : Nat}
    {state final : Arm64.State} {events : List InstructionEvent}
    (h : runToReturn prog returnAddress fuel state = some (events, final)) :
    Arm64.Steps prog state final ∧ final.status = .Running ∧ final.pc = returnAddress := by
  induction fuel generalizing state events final with
  | zero => contradiction
  | succ fuel ih =>
    rw [runToReturn] at h
    cases step : retire prog state with
    | none => simp [step] at h
    | some retired =>
      obtain ⟨instruction, after⟩ := retired
      have ⟨_, actual, running⟩ := retire_sound step
      simp only [step, Bind.bind, Option.bind] at h
      split at h
      next returned =>
        cases Option.some.inj h
        refine ⟨.step actual (.refl _), running, ?_⟩
        cases instruction <;> simp_all [returnsTo]
      next =>
        cases rest : runToReturn prog returnAddress fuel after with
        | none => simp [rest] at h
        | some result =>
          obtain ⟨tail, out⟩ := result
          simp only [rest] at h
          cases Option.some.inj h
          obtain ⟨steps, status, pc⟩ := ih rest
          exact ⟨.step actual steps, status, pc⟩

end Rlp.ARM64
