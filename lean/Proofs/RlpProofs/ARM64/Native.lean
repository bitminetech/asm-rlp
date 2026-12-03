import RlpProofs.Baseline
import RlpProofs.ARM64.Fetch
import Proofs.ARM64.ImportedAccess

namespace Rlp.ARM64

open Rlp.Baseline Rlp.Layout
open Crypto.Baseline (Authority Memory Region)

def nativeEntry : Function → Entry
  | .decode => .decode
  | .measure => .measure
  | .encodeSize => .encodeSize
  | .encode => .encode

def machineMemory (state : Arm64.State) : Memory :=
  state.mem.read8

def resume (external : Memory → Memory) (state : Arm64.State) : Arm64.State :=
  { state with mem := ⟨fun addr =>
    (state.mem.cells addr).map fun cell => (cell.1, external (machineMemory state) addr)⟩ }

private def byteAddresses (base : Addr) (bytes : Nat) : List Addr :=
  (List.range bytes).map fun off => base + BitVec.ofNat 64 off

def timingInputs (instruction : Arm64.Instr) (s : Arm64.State) : List Addr :=
  match instruction with
  | .dataProc1 w .CLZ _ rn => [s.readReg w rn]
  | .dataProc2 w .LSRV _ rn rm => [s.readReg w rn, s.readReg w rm]
  | _ => []

def observation (instruction : Arm64.Instr) (before : Arm64.State) : Event :=
  let accesses := Crypto.ARM64.Imported.dataAccesses instruction before
  let reads := accesses.filter (! ·.write)
  let writes := accesses.filter (·.write)
  { pc := before.pc
    fetched := byteAddresses before.pc 4
    reads := reads.flatMap fun access => byteAddresses access.address access.bytes
    writes := writes.flatMap fun access => byteAddresses access.address access.bytes
    sp := before.sp
    timingInputs := timingInputs instruction before }

def runScheduled (prog : Arm64.Program) (returnAddress : Addr) (external : Nat → Memory → Memory) :
    Nat → Nat → Arm64.State → Option (Arm64.State × List Event)
  | 0, _, _ => none
  | fuel + 1, tick, state => do
    let before := resume (external tick) state
    let (instruction, after) ← retire prog before
    let event := observation instruction before
    if returnsTo instruction after returnAddress then some (after, [event])
    else
      let (final, rest) ← runScheduled prog returnAddress external fuel (tick + 1) after
      some (final, event :: rest)

def nativeStack : Function → Nat
  | .decode | .measure => 0
  | .encodeSize => 32
  | .encode => 48

def argumentRegister (index : Nat) : Arm64.Reg :=
  .gpr (BitVec.ofNat 5 index)

structure NativeEntry (call : Call) (place : Placement) (authority : Authority)
    (state : Arm64.State) : Prop where
  status : state.status = .Running
  loaded : (program place.code.base).CodeLoaded state.mem
  codeSize : place.code.bytes = imageBytes
  pc : state.pc = (nativeEntry (function call)).address place.code.base
  arguments : ∀ index : Fin call.argumentPointers.length,
    state.readReg64 (argumentRegister index.val) = call.argumentPointers[index]
  stackTop : state.sp = place.stack.base + BitVec.ofNat 64 place.stack.bytes
  stackAligned : state.spAligned = true
  savedLink : state.readReg64 .x30 = place.returnAddress
  noCallerStackLink : place.callerLink.bytes = 0
  readable : ∀ addr, authority.readable addr → state.mem.canRead addr 1 = true
  writable : ∀ addr, authority.writable addr → state.mem.canWrite addr 1 = true

def returned (place : Placement) (before final : Arm64.State) : Prop :=
  final.status = .Running ∧ final.pc = place.returnAddress ∧ final.sp = before.sp ∧
    Crypto.ARM64.Imported.nonvolatile final = Crypto.ARM64.Imported.nonvolatile before ∧
    final.vregs = before.vregs

def instructionClass : Arm64.Instr → Bool
  | .ldr .. | .str .. | .ldp .. | .stp ..
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .bitfield ..
  | .logicalShift _ .ORR .. | .condSelect ..
  | .dataProc1 _ .CLZ .. | .dataProc2 _ .LSRV ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .ret .. | .nop => true
  | _ => false

theorem linked_instruction_classes :
    imageWords.toList.all (fun word =>
      ((Arm64.decode word).map instructionClass).getD false) = true := by
  decide +kernel

/-- The target timing profile assigns an instruction cost based on its public
class and addresses. The witness for each class uses the word at the trace PC. -/
def timing (initial : Arm64.State) (events : List Event) : Prop :=
  ∀ event ∈ events, ∃ instruction,
    Arm64.decode (initial.mem.read32 event.pc) = some instruction ∧ instructionClass instruction = true

private def containsCode (entry : Entry) (off : Nat) : Prop :=
  entry.offset ≤ off ∧ off <
    match entry with
    | .decode => 0x234
    | .measure => 0x348
    | .encodeSize => 0x390
    | .encode => imageBytes

def callsAndEffects (function : Function) (initial : Arm64.State) (events : List Event) : Prop :=
  let root := nativeEntry function
  let base := initial.pc - BitVec.ofNat 64 root.offset
  ∀ event ∈ events,
    let off := (event.pc - base).toNat
    containsCode root off ∨ ((function = .encodeSize ∨ function = .encode) ∧ containsCode .measure off)

private def outputRegions : Call → List Region
  | .decode _ items _ data =>
    match Rlp.Reference.rlp_decode data items.bytes with
    | .ok records => [⟨items.base + 8, 16 + 32 * records.size⟩]
    | .error _ => [⟨items.base + 24, 32 * Rlp.Reference.recordsThatFit items.bytes⟩]
  | .measure .. => []
  | .encodeSize _ _ scratch out _ _ records data =>
    match Rlp.Reference.rlp_encode_size records data scratch.bytes with
    | .ok _ => [out]
    | .error _ => []
  | .encode _ _ scratch out _ _ records data =>
    match Rlp.Reference.rlp_encode records data scratch.bytes out.bytes with
    | .ok bytes => [⟨out.base + 8, 16 + bytes.size⟩]
    | .error _ => []

private def ScratchDisclosed (scratch : Region) (records : Array Rlp.Reference.Record)
    (data : ByteArray) (final : Arm64.State) (events : List Event) : Prop :=
  ∀ event ∈ events, ∀ addr ∈ event.writes, scratch.Contains addr →
    ∃ i : Fin records.size,
      let offset := 8 + 8 * i.val
      (Region.mk (scratch.base + BitVec.ofNat 64 offset) 8).Contains addr ∧
        WordAt (machineMemory final) scratch.base offset ((Rlp.Reference.lengths records data)[i.val]!)

private def scratchDisclosed (call : Call) (final : Arm64.State) (events : List Event) : Prop :=
  match call with
  | .decode .. => True
  | .measure _ _ scratch _ _ records data
  | .encodeSize _ _ scratch _ _ _ records data
  | .encode _ _ scratch _ _ _ records data =>
    ScratchDisclosed scratch records data final events

/-- The result layout controls the exposed bytes and status. Scratch and the
owned stack may be written, and nonvolatile integer and SIMD registers persist.
Scratch stores expose only measured lengths. Output stores use the result's
actual extent without including output padding or unused capacity. -/
def disclosures (call : Call) (initial final : Arm64.State) (events : List Event) : Prop :=
  let bytes := nativeStack (function call)
  let stack : Region := ⟨initial.sp - BitVec.ofNat 64 bytes, bytes⟩
  call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
    Crypto.ARM64.Imported.nonvolatile final = Crypto.ARM64.Imported.nonvolatile initial ∧
    final.vregs = initial.vregs ∧
    scratchDisclosed call final events ∧
    ∀ event ∈ events, ∀ addr ∈ event.writes,
      stack.Contains addr ∨ (∃ region ∈ outputRegions call, region.Contains addr) ∨
      match call with
      | .decode .. => False
      | .measure _ _ scratch .. | .encodeSize _ _ scratch .. | .encode _ _ scratch .. =>
        (Region.mk (scratch.base + 8) (scratch.bytes - 8)).Contains addr

def target : Target Arm64.State where
  memory := machineMemory
  status := fun state => (state.readReg64 .x0).toNat
  stackBytes := nativeStack
  entry := NativeEntry
  returned := returned
  run := fun placement _ external fuel state =>
    runScheduled (program placement.code.base) placement.returnAddress external fuel 0 state
  timing := timing
  callsAndEffects := callsAndEffects
  disclosures := disclosures

end Rlp.ARM64
