import RlpModels.X86_64.Layout

namespace Rlp.X86_64

open X86

def readBytes (memory : Mem) (address : Val) (length : Nat) : Array UInt8 :=
  Array.ofFn fun index : Fin length => UInt8.ofBitVec (memory.read (address + BitVec.ofNat 64 index.val))

/-- Actual permitted entry code agrees with every linked instruction byte.
Unreachable alignment bytes need not agree across ELF, Mach-O and PE. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites, readBytes memory (base + BitVec.ofNat 64 site.offset) site.length = site.bytes

/-- Fetch using the linked instruction-start map for bounds, then decode from
the bytes read at the live program counter. -/
def fetchForm (base : Val) (state : Cpu) : Option (Form × Nat) := do
  let site ← siteAt (state.rip - base).toNat
  let actual := readBytes state.mem state.rip site.length
  guard (actual == site.bytes)
  decodeForm actual 0

theorem fetchForm_at {base : Val} {state : Cpu} {site : Site}
    (loaded : ImageLoaded base state.mem) (pc : state.rip = base + BitVec.ofNat 64 site.offset)
    (located : siteAt site.offset = some site) :
    fetchForm base state = decodeForm site.bytes 0 := by
  have member : site ∈ sites := List.mem_of_find?_eq_some located
  obtain ⟨r, _, belongs⟩ := List.mem_flatMap.mp member
  obtain ⟨inside, _, _, _, _⟩ := site_checked belongs
  have small : site.offset < 2 ^ 64 := by
    have limit : image.size < 2 ^ 64 := by decide +kernel
    unfold Site.next at inside
    omega
  have delta : (state.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have bytes : readBytes state.mem state.rip site.length = site.bytes := pc.symm ▸ loaded site member
  simp [fetchForm, delta, located, bytes, guard]

def imageDecode (offset : Nat) : Option (Form × Nat) := do
  let site ← siteAt offset
  decodeForm site.bytes 0

theorem imageDecode_site {offset length : Nat} {form : Form}
    (decoded : imageDecode offset = some (form, length)) :
    ∃ site, siteAt offset = some site ∧ site.offset = offset ∧ site.length = length ∧
      decodeForm site.bytes 0 = some (form, length) := by
  unfold imageDecode at decoded
  cases located : siteAt offset with
  | none => simp [located] at decoded
  | some site =>
    have matchingOffset : (site.offset == offset) = true :=
      List.find?_some (p := fun (site : Site) => site.offset == offset) located
    have sameOffset := beq_iff_eq.mp matchingOffset
    have member : site ∈ sites := List.mem_of_find?_eq_some located
    obtain ⟨r, _, belongs⟩ := List.mem_flatMap.mp member
    obtain ⟨_, _, f, actual, _⟩ := site_checked belongs
    change (siteAt offset).bind (fun site => decodeForm site.bytes 0) =
      some (form, length) at decoded
    rw [located] at decoded
    change decodeForm site.bytes 0 = some (form, length) at decoded
    rw [actual] at decoded
    injection decoded with pair
    have equalLength : site.length = length := congrArg Prod.snd pair
    exact ⟨site, rfl, sameOffset, equalLength, actual.trans (congrArg some pair)⟩

inductive AccessKind where
  | fetch | read | write
  deriving Repr, DecidableEq

structure Access where
  kind : AccessKind
  address : Val
  length : Nat
  deriving Repr, DecidableEq

private def operandAccess (state : Cpu) (next : Val) (kind : AccessKind) (size : Size) :
    Operand → List Access
  | .mem address => [⟨kind, address.addr state next, size.bytes⟩]
  | _ => []

/-- Decode-derived addresses and widths in execution order. In particular a
relative call pushes its link and each return reads one stack word. -/
def Form.accesses (form : Form) (length : Nat) (state : Cpu) : List Access :=
  let next := state.rip + BitVec.ofNat 64 length
  let read := operandAccess state next .read
  let write := operandAccess state next .write
  let sp := state.regs.get .rsp
  match form with
  | .move size dst src => read size src ++ write size dst
  | .zeroByte _ _ src => read .b src
  | .binary kind size dst src =>
    read size dst ++ read size src ++ (if kind = .cmp ∨ kind = .test then [] else write size dst)
  | .count _ size dst | .shift _ size dst _ => read size dst ++ write size dst
  | .scan size _ src | .conditionalMove _ size _ src => read size src
  | .push _ | .call _ => [⟨.write, sp - 8, 8⟩]
  | .pop _ | .ret => [⟨.read, sp, 8⟩]
  | .address .. | .branch .. | .jump .. => []

structure Event where
  pc : Val
  sp : Val
  length : Nat
  accesses : List Access
  timingInputs : List Val := []
  deriving Repr, DecidableEq

def observation (form : Form) (length : Nat) (state : Cpu) : Event :=
  let next := state.rip + BitVec.ofNat 64 length
  let inputs := match form with
    | .scan size _ src => [state.readOperand size next src]
    | .shift _ size dst .cl => [state.readOperand size next dst, state.getReg .b .rcx]
    | _ => []
  ⟨state.rip, state.regs.get .rsp, length, ⟨.fetch, state.rip, length⟩ :: form.accesses length state, inputs⟩

/-- Guards belong to the platform. The successor CPU is computed by the
pinned ISA semantics, and a stopped successor is rejected. -/
def stepLoaded (base : Val) (allowed : Access → Bool) (state : Cpu) :
    Option (Form × Event × Cpu) := do
  guard (!state.stopped)
  let (form, length) ← fetchForm base state
  let event := observation form length state
  guard (event.accesses.all allowed)
  let next := X86.step ⟨form.operation, length⟩ state
  guard (!next.stopped)
  return (form, event, next)

theorem stepLoaded_of_site {base : Val} {state : Cpu} {site : Site} {allowed : Access → Bool} {form : Form}
    (loaded : ImageLoaded base state.mem) (pc : state.rip = base + BitVec.ofNat 64 site.offset)
    (located : siteAt site.offset = some site) (decoded : decodeForm site.bytes 0 = some (form, site.length))
    (live : state.stopped = false) (enabled : (observation form site.length state).accesses.all allowed = true)
    (retires : (X86.step ⟨form.operation, site.length⟩ state).stopped = false) :
    stepLoaded base allowed state =
      some (form, observation form site.length state, X86.step ⟨form.operation, site.length⟩ state) := by
  simp only [stepLoaded, live, Bool.not_false, guard, if_true, Bind.bind, Option.bind,
    fetchForm_at loaded pc located, decoded, enabled, retires]
  rfl

theorem stepLoaded_of_image {base : Val} {state : Cpu} {allowed : Access → Bool}
    {offset length : Nat} {form : Form}
    (loaded : ImageLoaded base state.mem) (pc : state.rip = base + BitVec.ofNat 64 offset)
    (decoded : imageDecode offset = some (form, length))
    (live : state.ms = none) (enabled : (observation form length state).accesses.all allowed = true)
    (retires : (X86.step ⟨form.operation, length⟩ state).ms = none) :
    stepLoaded base allowed state =
      some (form, observation form length state, X86.step ⟨form.operation, length⟩ state) := by
  obtain ⟨site, located, off, len, decode⟩ := imageDecode_site decoded
  subst offset
  subst length
  exact stepLoaded_of_site loaded pc located decode
    (by simp [Cpu.stopped, live]) enabled (by simp [Cpu.stopped, retires])

abbrev Schedule := Nat → Cpu → Mem

def sequential : Schedule := fun _ state => state.mem

def Form.depthAfter (form : Form) (depth : Nat) : Nat :=
  match form with
  | .call _ => depth + 1
  | .ret => depth - 1
  | _ => depth

/-- Track the internal call depth so that `rlp_measure` returning inside an
encoding call does not count as the caller's first return. -/
def runUntilReturn (base : Val) (allowed : Access → Bool) (schedule : Schedule) :
    Nat → Nat → Nat → Cpu → Option (Cpu × List Event)
  | 0, _, _, _ => none
  | fuel + 1, depth, tick, state => do
    let ready := { state with mem := schedule tick state }
    let (form, event, next) ← stepLoaded base allowed ready
    if form = .ret ∧ depth = 0 then
      return (next, [event])
    else
      let (out, events) ← runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next
      return (out, event :: events)

/-- A sequential instruction segment can be prepended to any returning
execution from its endpoint, preserving the instruction observations. -/
theorem runUntilReturn_prepend {base : Val} {allowed : Access → Bool} {fuel tick depth : Nat}
    {state next out : Cpu} {form : Form} {event : Event} {events : List Event}
    (step : stepLoaded base allowed state = some (form, event, next))
    (continues : form ≠ .ret ∨ depth ≠ 0)
    (tail : runUntilReturn base allowed sequential fuel
      (form.depthAfter depth)
      (tick + 1) next = some (out, events)) :
    runUntilReturn base allowed sequential (fuel + 1) depth tick state = some (out, event :: events) := by
  rw [runUntilReturn.eq_2]
  simp only [sequential]
  rw [step]
  have inner : ¬ (form = .ret ∧ depth = 0) :=
    fun ⟨ret, zero⟩ => continues.elim (fun h => h ret) (fun h => h zero)
  simp [Bind.bind, Option.bind, inner, tail]

theorem runUntilReturn_return {base : Val} {allowed : Access → Bool} {fuel tick : Nat}
    {state out : Cpu} {event : Event}
    (step : stepLoaded base allowed state = some (.ret, event, out)) :
    runUntilReturn base allowed sequential (fuel + 1) 0 tick state = some (out, [event]) := by
  rw [runUntilReturn.eq_2]
  simp only [sequential]
  rw [step]
  rfl

/-- Adding fuel after a successful caller return leaves its state and trace
unchanged. The schedule tick is determined by retired instructions. -/
theorem runUntilReturn_moreFuel (base : Val) (allowed : Access → Bool) (schedule : Schedule)
    {fuel depth tick : Nat} {state out : Cpu} {events : List Event}
    (finished : runUntilReturn base allowed schedule fuel depth tick state = some (out, events))
    (extra : Nat) :
    runUntilReturn base allowed schedule (fuel + extra) depth tick state = some (out, events) := by
  induction fuel generalizing depth tick state out events with
  | zero => contradiction
  | succ fuel ih =>
    have fuelOrder : fuel + 1 + extra = (fuel + extra) + 1 := by omega
    rw [fuelOrder, runUntilReturn.eq_2]
    rw [runUntilReturn.eq_2] at finished
    cases fetched : stepLoaded base allowed { state with mem := schedule tick state } with
    | none => simp [fetched, Bind.bind, Option.bind] at finished
    | some row =>
      obtain ⟨form, event, next⟩ := row
      simp only [fetched, Bind.bind, Option.bind] at finished ⊢
      by_cases done : form = .ret ∧ depth = 0
      · simpa only [if_pos done] using finished
      · rw [if_neg done] at finished ⊢
        cases localRun : runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next with
        | none => simp [localRun] at finished
        | some result =>
          obtain ⟨last, tail⟩ := result
          simp only [localRun, pure, Option.some.injEq, Prod.mk.injEq] at finished
          obtain ⟨rfl, rfl⟩ := finished
          rw [ih localRun]
          rfl

end Rlp.X86_64
