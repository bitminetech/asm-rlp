import RlpReference.Layout

namespace Rlp.Baseline
open Crypto.Baseline Rlp.Layout

inductive Function where
  | decode | measure | encodeSize | encode
  deriving DecidableEq

def function : Call → Function
  | .decode .. => .decode
  | .measure .. => .measure
  | .encodeSize .. => .encodeSize
  | .encode .. => .encode

structure Placement where
  code : Region
  stack : Region
  returnAddress : Address
  /-- At x86 entry this holds the 8-byte caller link, empty on link-register ISAs. -/
  callerLink : Region

def Placement.footprint (p : Placement) (c : Call) (a : Address) : Prop :=
  ∃ region ∈ p.code :: p.stack :: c.inputs ++ c.mutableRegions, region.Contains a

def Placement.valid (p : Placement) (c : Call) (auth : Authority) : Prop :=
  p.code.Valid ∧ p.stack.Valid ∧ p.callerLink.Valid ∧ ¬ p.code.Contains p.returnAddress ∧
  (∀ a, p.callerLink.Contains a → p.stack.Contains a) ∧
  Separated (p.code :: c.inputs) (p.stack :: c.mutableRegions) ∧
  (∀ a, p.code.Contains a → auth.executable a) ∧
  (∀ a, c.inputReadable a ∨ c.headerReadable a ∨ p.stack.Contains a → auth.readable a) ∧
  (∀ a, p.stack.Contains a ∨ (∃ w ∈ c.mutableRegions, w.Contains a) →
    auth.readable a ∧ auth.writable a)

structure Event where
  pc : Address
  fetched : List Address
  reads : List Address
  writes : List Address
  sp : Address
  /-- Operands whose values may change instruction latency in this ISA profile. -/
  timingInputs : List Address := []
  deriving DecidableEq

/-- The register state and memory qualifiers of the actual ISA step determine
these events. A run ends at the first return to the original caller. -/
structure Target (State : Type) where
  memory : State → Memory
  status : State → Nat
  stackBytes : Function → Nat
  entry : Call → Placement → Authority → State → Prop
  returned : Placement → State → State → Prop
  run : Placement → Authority → (Nat → Memory → Memory) → Nat → State → Option (State × List Event)
  /-- Each instruction has input-independent timing within its declared public class. -/
  timing : State → List Event → Prop
  /-- Only code in the linked routines can execute, including internal calls;
  the function performs no OS action, allocation, transfer or later access. -/
  callsAndEffects : Function → State → List Event → Prop
  /-- Observable writes and register results reveal only the declared outputs
  and permitted public data, including on failure. -/
  disclosures : Call → State → State → List Event → Prop

/-- The offset representation admits a stack whose one-past-end pointer wraps to
zero. A push or pre-indexed store may access its newly allocated frame in the
same instruction. On return the caller owns the cursor at the end of the grant. -/
def StackAccess (stack : Region) (e : Event) (rest : List Event) : Prop :=
  let before := (e.sp - stack.base).toNat
  let after := (rest.head?.map (fun next => (next.sp - stack.base).toNat)).getD stack.bytes
  before ≤ stack.bytes ∧
    ∀ addr ∈ e.reads ++ e.writes, stack.Contains addr →
      min before after ≤ (addr - stack.base).toNat

def SafeTrace (c : Call) (p : Placement) (auth : Authority) :
    List Address → List Event → Prop
  | _, [] => True
  | written, e :: rest =>
    e.pc ∈ e.fetched ∧
    (∀ a ∈ e.fetched, p.code.Contains a ∧ auth.executable a) ∧
    (∀ a ∈ e.reads, auth.readable a ∧
      (c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ a ∈ written)) ∧
    (∀ a ∈ e.writes, auth.writable a ∧
      (p.stack.Contains a ∨ ∃ w ∈ c.mutableRegions, w.Contains a)) ∧
    StackAccess p.stack e rest ∧
    SafeTrace c p auth (e.writes ++ written) rest

def Entry {S} (t : Target S) (f : Function) (c : Call) (p : Placement) (a : Authority) (s : S) :
    Prop := function c = f ∧ c.valid (t.memory s) ∧ p.valid c a ∧
      p.stack.bytes = t.stackBytes f ∧ t.entry c p a s

/-- The successful execution must exist for each admitted entry, even when
the reference returns an error. Schedules may change all unborrowed memory. -/
structure Equal {S} (t : Target S) (f : Function) : Prop where
  execution : ∀ c p a s external, Entry t f c p a s →
    Preserves (p.footprint c) external →
    ∃ final trace, t.run p a external c.instructionBound s = some (final, trace) ∧
      t.returned p s final ∧ c.resultAt (t.memory final) (t.status final) ∧
      trace.length ≤ c.instructionBound ∧ SafeTrace c p a [] trace ∧
      t.callsAndEffects f s trace ∧ t.timing s trace ∧ t.disclosures c s final trace ∧
      (∀ region ∈ c.inputs, ∀ addr, region.Contains addr → t.memory final addr = t.memory s addr) ∧
      (∀ addr, p.code.Contains addr → t.memory final addr = t.memory s addr)
  frame : ∀ c p a s, Entry t f c p a s →
    ∀ final trace, t.run p a (fun _ m => m) c.instructionBound s = some (final, trace) →
    ∀ addr, ¬ p.stack.Contains addr → (∀ w ∈ c.mutableRegions, ¬ w.Contains addr) →
      t.memory final addr = t.memory s addr
  publicTrace : ∀ c d p a s u ex ey, Entry t f c p a s → Entry t f d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, t.run p a ex c.instructionBound s = some (x, tx) →
      t.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ t.status x = t.status y

  publicOutput : ∀ c d p a s u ex ey, Entry t f c p a s → Entry t f d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, t.run p a ex c.instructionBound s = some (x, tx) →
      t.run p a ey d.instructionBound u = some (y, ty) →
      ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬ c.permitsSecretOutput addr →
        t.memory s addr = t.memory u addr → t.memory x addr = t.memory y addr

end Rlp.Baseline
