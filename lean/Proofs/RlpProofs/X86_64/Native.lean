import RlpModels.X86_64.Execution
import RlpProofs.Baseline

namespace Rlp.X86_64

open X86 Crypto.Baseline

def memory (state : Cpu) : Memory := state.mem.read

private def memoryBytes (bytes : Memory) : List (Val × BitVec 8) :=
  (List.range (2 ^ 64)).map fun n =>
    let address := BitVec.ofNat 64 n
    (address, bytes address)

/-- Materialize an arbitrary scheduled memory on the finite architectural
address space. The executable sequential model can keep its sparse memory. -/
def materialize (bytes : Memory) : Mem := ⟨memoryBytes bytes⟩

private theorem read_address_value (entries : List (Val × BitVec 8)) (bytes : Memory) (address : Val)
    (present : (address, bytes address) ∈ entries)
    (contents : ∀ p ∈ entries, p.2 = bytes p.1) :
    (Mem.mk entries).read address = bytes address := by
  change (match entries.find? (fun p => p.1 == address) with
    | some p => p.2 | none => 0) = bytes address
  cases found : entries.find? (fun p => p.1 == address) with
  | none =>
    exact ((List.find?_eq_none.mp found) _ present) (by simp) |>.elim
  | some p =>
    have matchingKey : (p.1 == address) = true := List.find?_some (p := fun (p : Val × BitVec 8) => p.1 == address) found
    have key := beq_iff_eq.mp matchingKey
    exact (contents p (List.mem_of_find?_eq_some found)).trans (congrArg bytes key)

theorem materialize_read (bytes : Memory) (address : Val) :
    (materialize bytes).read address = bytes address := by
  refine read_address_value (memoryBytes bytes) bytes address ?_ ?_
  · apply List.mem_map.mpr
    exact ⟨address.toNat, List.mem_range.mpr address.isLt, by simp⟩
  · intro p inside
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
    rfl

def resume (external : Nat → Memory → Memory) : Schedule :=
  fun tick state => materialize (external tick (memory state))

def Access.addresses (access : Access) : List Val :=
  (List.range access.length).map fun offset => access.address + BitVec.ofNat 64 offset

noncomputable def permits (authority : Authority) (access : Access) : Bool := by
  classical
  exact decide (∀ address ∈ access.addresses, match access.kind with
    | .fetch => authority.executable address
    | .read => authority.readable address
    | .write => authority.writable address)

def Event.public (event : Event) : Rlp.Baseline.Event :=
  let trace := fun kind => (event.accesses.filter (fun access => decide (access.kind = kind))).flatMap
    Access.addresses
  ⟨event.pc, trace .fetch, trace .read, trace .write, event.sp⟩

def routine : Rlp.Baseline.Function → Routine
  | .decode => .decode
  | .measure => .measure
  | .encodeSize => .encodeSize
  | .encode => .encode

def stackBytes : Rlp.Baseline.Function → Nat
  | .decode => 56
  | .measure => 8
  | .encodeSize => 40
  | .encode => 72

/-- At an x86-64 System V callee entry, RSP points to the saved return address.
The same ISA and core convention are used in all three linked images. -/
structure EntryState (call : Rlp.Layout.Call) (place : Rlp.Baseline.Placement) (state : Cpu) : Prop where
  codeSize : image.size ≤ place.code.bytes
  loaded : ImageLoaded place.code.base state.mem
  pc : state.rip = place.code.base + BitVec.ofNat 64 (routine (Rlp.Baseline.function call)).offset
  live : state.ms = none
  df : state.flags.df = false
  arguments :
    ([GPR.rdi, .rsi, .rdx, .rcx].take call.argumentPointers.length).map state.regs.get =
      call.argumentPointers
  stackAligned : (state.regs.get .rsp).toNat % 16 = 8
  stackTop : (state.regs.get .rsp).toNat + 8 = place.stack.base.toNat + place.stack.bytes
  linkBase : place.callerLink.base = state.regs.get .rsp
  linkSize : place.callerLink.bytes = 8
  link : state.mem.readSize .q (state.regs.get .rsp) = place.returnAddress
  canonicalReturn : canonical place.returnAddress = true
  canonicalFootprint : ∀ address, place.footprint call address → canonical address = true

def calleeSaved : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def returned (place : Rlp.Baseline.Placement) (before after : Cpu) : Prop :=
  after.rip = place.returnAddress ∧
  after.regs.get .rsp = before.regs.get .rsp + 8 ∧
  (∀ r ∈ calleeSaved, after.regs.get r = before.regs.get r) ∧
  after.flags.df = false ∧ after.ms = none

noncomputable def scheduledRun (place : Rlp.Baseline.Placement) (authority : Authority)
    (external : Nat → Memory → Memory) (fuel : Nat) (state : Cpu) :
    Option (Cpu × List Rlp.Baseline.Event) :=
  (runUntilReturn place.code.base (permits authority) (resume external) fuel 0 0 state).map
    (fun (out, events) => (out, events.map Event.public))

end Rlp.X86_64
