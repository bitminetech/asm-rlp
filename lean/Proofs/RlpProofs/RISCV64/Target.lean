import RlpProofs.Baseline
import RlpProofs.RISCV64.Schedule
import Proofs.RISCV64.SailExecution

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Authority Memory)
open Rlp.Baseline (Event Function Placement Target)

def routine : Function → Routine
  | .decode => .decode
  | .measure => .measure
  | .encodeSize => .encodeSize
  | .encode => .encode

def stackBytes : Function → Nat
  | .decode | .measure => 0
  | .encodeSize => 32
  | .encode => 48

structure State where
  cpu : CPU
  machine : Machine

/-- Byte snapshots have the same access authority before every retirement. -/
noncomputable def memoryView (authority : Authority) (bytes : Memory) : Crypto.RISCV64.Memory :=
  Arm64.Memory.ofFn bytes fun a => by
    classical
    exact if authority.readable a ∨ authority.writable a ∨ authority.executable a then
      some { r := decide (authority.readable a)
             w := decide (authority.writable a)
             x := decide (authority.executable a) }
    else none

@[simp] theorem read_memoryView (authority : Authority) (bytes : Memory) (a : Addr) :
    (memoryView authority bytes).read8 a = bytes a := rfl

/-- Resume bytes while keeping the current permissions and the representation of
unmapped zero bytes. In particular, an idle resume is the identity on memory. -/
def overlayBytes (bytes : Memory) (old : Crypto.RISCV64.Memory) : Crypto.RISCV64.Memory :=
  ⟨fun a => match old.cells a with
    | some (permissions, _) => some (permissions, bytes a)
    | none => if bytes a = 0 then none else some (none, bytes a)⟩

theorem overlay_preserves {m : Crypto.RISCV64.Memory} {bytes : Memory} (a : Addr)
    (unchanged : bytes a = m.read8 a) :
    (overlayBytes bytes m).cells a = m.cells a := by
  unfold overlayBytes
  cases h : m.cells a with
  | none => simp [h, unchanged, Arm64.Memory.read8]
  | some c => cases c; simp [h, unchanged, Arm64.Memory.read8]

theorem overlay_idle (m : Crypto.RISCV64.Memory) : overlayBytes m.read8 m = m := by
  cases m with
  | mk cells =>
    apply congrArg Arm64.Memory.mk
    funext a
    exact overlay_preserves a rfl

def externalSchedule {P : Addr → Prop} (advance : Nat → Memory → Memory)
    (protectedBytes : Crypto.Baseline.Preserves P advance) : Crypto.RISCV64.MemorySchedule P where
  advance tick s := overlayBytes (advance tick s.mem.read8) s.mem
  preserves tick s a held := (overlay_preserves a (protectedBytes tick s.mem.read8 a held)).symm

def addressSpan (a : Addr) (n : Nat) : List Addr :=
  (List.range n).map fun j => a + BitVec.ofNat 64 j

def observation (op : Op) (s : CPU) : Event where
  pc := s.pc
  fetched := addressSpan s.pc (fetchFootprint s.mem s.pc)
  reads := (op.accesses s).flatMap fun
    | .read address width => addressSpan address width.bytes
    | _ => []
  writes := (op.accesses s).flatMap fun
    | .write address width => addressSpan address width.bytes
    | _ => []
  sp := s.reg 2#5

def atCallerReturn (p : Placement) (op : Op) (after : CPU) : Bool :=
  decide (op.flow 0 = .ret) && after.pc == p.returnAddress

/-- The budget counts successful Sail retirements, including internal calls.
    The run stops when the enclosing routine retires its return. -/
noncomputable def runFrom (p : Placement) (advance : Nat → Memory → Memory) :
    Nat → Nat → State → Option (State × List Event)
  | 0, _, _ => none
  | fuel + 1, tick, state => do
    let live := state.cpu.write (overlayBytes (advance tick state.cpu.mem.read8) state.cpu.mem)
    let machine := resumeRAM state.machine live.mem
    let .ok (some ast) next := stepScalar.run machine | none
    let bits := instructionBits live.mem live.pc
    let op ← project (fetchedBytes bits, ast)
    guard ((op.accesses live).all (Access.permitted live.mem))
    let e := observation op live
    let after := op.step live
    let pair := ⟨after, next⟩
    if atCallerReturn p op after then
      some (pair, [e])
    else
      let (out, rest) ← runFrom p advance fuel (tick + 1) pair
      return (out, e :: rest)

structure Entry (call : Rlp.Layout.Call) (p : Placement) (authority : Authority) (s : State) : Prop where
  registers : ∀ i : Fin call.argumentPointers.length,
    s.cpu.reg (BitVec.ofNat 5 (10 + i.val)) = call.argumentPointers[i.val]
  sp : s.cpu.reg 2#5 = p.stack.base + BitVec.ofNat 64 p.stack.bytes
  stackAligned : (s.cpu.reg 2#5).toNat % 16 = 0
  link : s.cpu.reg 1#5 = p.returnAddress
  linkAligned : p.returnAddress.toNat % 2 = 0
  pc : s.cpu.pc = (routine (Rlp.Baseline.function call)).address p.code.base
  baseAligned : p.code.base.toNat % 4 = 0
  noStackLink : p.callerLink.bytes = 0
  grants : s.cpu.mem = memoryView authority s.cpu.mem.read8
  image : LinkedImage p.code.base s.cpu
  code : ∀ (r : Routine) j, j < byteLength r.instructions + 2 →
    p.code.Contains (r.address p.code.base + BitVec.ofNat 64 j)
  ram : ∀ a, p.footprint call a → RAMWindow a 1
  board : ScalarBoard s.machine
  view : StateAgrees s.machine s.cpu

def calleeSaved : List (BitVec 5) := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Returned (p : Placement) (s out : State) : Prop :=
  out.machine.regs.get? .PC = some p.returnAddress ∧
    ∀ reg ∈ calleeSaved, readGpr out.machine reg = readGpr s.machine reg

def allowedRoutine (entry : Function) (r : Routine) : Prop :=
  r = routine entry ∨ (entry = .encodeSize ∨ entry = .encode) ∧ r = .measure

/-- For all projected sites, the decoder and the successful Sail step support
    the integer instruction. An internal call can only enter measure. -/
def supportedEffects (entry : Function) (s : State) (trace : List Event) : Prop :=
  let base := s.cpu.pc - BitVec.ofNat 64 (routine entry).offset
  ∀ event ∈ trace, ∃ r off op,
    allowedRoutine entry r ∧ event.pc = r.address base + BitVec.ofNat 64 off ∧
    r.opAt off = some op

/-- The RV64 profile admits one unit per supported instruction. The admission
    certificate uses its live bytes and Sail's decoding of the operands. -/
def timingUnits (_ : Op) : Nat := 1

def scalarTiming (s : State) (trace : List Event) : Prop :=
  ∀ e ∈ trace, ∃ width ast op,
    decodeFetched s.machine (instructionBits s.cpu.mem e.pc) = some (width, .ok ast s.machine) ∧
    project (width, ast) = some op ∧ op.valid = true ∧ timingUnits op = 1 ∧
    e.fetched = addressSpan e.pc (fetchFootprint s.cpu.mem e.pc)

private def status (s : State) : Nat :=
  ((readGpr s.machine 10#5).getD 0).toNat

private def preservesRegion (before after : State) (r : Crypto.Baseline.Region) : Prop :=
  ∀ a, r.Contains a → after.cpu.mem.read8 a = before.cpu.mem.read8 a

/-- The ABI publishes only the result and status. In particular an encoding
    refusal leaves the published output untouched, and a successful encoder
    preserves unused room and the capacity field. -/
def disclosures (call : Rlp.Layout.Call) (before after : State) (_ : List Event) : Prop :=
  call.resultAt after.cpu.mem.read8 (status after) ∧
  match call with
  | .encodeSize _ _ scratch size _ _ _ _ =>
    preservesRegion before after ⟨scratch.base, 8⟩ ∧
      (status after ≠ 0 → preservesRegion before after size)
  | .encode _ _ scratch out _ _ records data =>
    preservesRegion before after ⟨scratch.base, 8⟩ ∧
    preservesRegion before after ⟨out.base, 8⟩ ∧
    match Rlp.Reference.rlp_encode records data scratch.bytes out.bytes with
    | .error _ => preservesRegion before after out
    | .ok bytes => ∀ a, out.Contains a →
      ¬ (Crypto.Baseline.Region.mk (out.base + 8#64) (16 + bytes.size)).Contains a →
      after.cpu.mem.read8 a = before.cpu.mem.read8 a
  | .measure _ _ scratch .. => preservesRegion before after ⟨scratch.base, 8⟩
  | .decode _ items .. => preservesRegion before after ⟨items.base, 8⟩

noncomputable def target : Target State where
  memory s := s.cpu.mem.read8
  status := status
  stackBytes := stackBytes
  entry := Entry
  returned := Returned
  run p _ advance fuel s := runFrom p advance fuel 0 s
  timing := scalarTiming
  callsAndEffects := supportedEffects
  disclosures := disclosures

end Rlp.RISCV64
