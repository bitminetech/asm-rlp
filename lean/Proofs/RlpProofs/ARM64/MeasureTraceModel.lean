import RlpProofs.ARM64.MeasurePath
import RlpProofs.ChildSum
import RlpReference.Layout

namespace Rlp.ARM64

open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)
open Crypto.ARM64.Imported

/-- Observation at a known image-relative instruction site. -/
def measureSiteEvent (base sp : Addr) (offset : Nat) (reads writes operands : List Addr := []) : Event :=
  { measureEvent (base + BitVec.ofNat 64 offset) sp reads with
    writes, timingInputs := operands }

def measureDispatchEvents (base sp row : Addr) : List Event :=
  [measureSiteEvent base sp 0x270, measureSiteEvent base sp 0x274, measureSiteEvent base sp 0x278,
    measureSiteEvent base sp 0x27c (measureByteRange row 8 ++ measureByteRange (row + 8) 8),
    measureSiteEvent base sp 0x280, measureSiteEvent base sp 0x284]

def measureLeafLoadEvents (base sp lengthAddress : Addr) : List Event :=
  [measureSiteEvent base sp 0x288 (measureByteRange lengthAddress 8),
    measureSiteEvent base sp 0x28c, measureSiteEvent base sp 0x290]

def measureSingletonEvents (base sp byteAddress : Addr) (small : Bool) : List Event :=
  [measureSiteEvent base sp 0x294 [byteAddress], measureSiteEvent base sp 0x298,
    measureSiteEvent base sp 0x29c] ++
    if small then [measureSiteEvent base sp 0x2a0, measureSiteEvent base sp 0x2a4] else []

def scalarEvents (base sp : Addr) (offset count : Nat) : List Event :=
  (List.range count).map fun idx => measureSiteEvent base sp (offset + 4 * idx)

def measureClzEvents (base sp : Addr) (offset : Nat) (payload : Addr) : List Event :=
  measureSiteEvent base sp offset [] [] [payload] :: scalarEvents base sp (offset + 4) 6

def measureHeaderEvents (base sp : Addr) (offset : Nat) (payload : Addr) : List Event :=
  measureClzEvents base sp offset payload ++ scalarEvents base sp (offset + 28) 2

theorem CheckedFragment.scalar_observations {base : Addr} {s : Arm64.State}
    {offset : Nat} {instructions : List Arm64.Instr}
    (fragment : CheckedFragment offset instructions)
    (preserved : ∀ inst ∈ instructions, ∀ q, dataAccesses inst q = [] ∧ timingInputs inst q = [] ∧
      ((program base).evalInst inst q).sp = q.sp)
    (pc : s.pc = base + BitVec.ofNat 64 offset) :
    fragmentObservations (program base) s instructions = scalarEvents base s.sp offset instructions.length := by
  induction fragment generalizing s with
  | done => rfl
  | @next offset inst rest bound decoded linear checked ih =>
    let q := (program base).evalInst inst s
    obtain ⟨data, time, stack⟩ := preserved inst List.mem_cons_self s
    have next : q.pc = base + BitVec.ofNat 64 (offset + 4) := by
      rw [show q.pc = s.pc + 4 from (linear (program base) s).1, pc,
        BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have tail := ih (fun i h => preserved i (List.mem_cons_of_mem _ h)) next
    change observation inst s :: fragmentObservations (program base) q rest = _
    rw [tail, show q.sp = s.sp from stack]
    have ordinary : observation inst s = measureEvent s.pc s.sp := by
      simp [observation, data, time]
      rfl
    rw [ordinary, pc]
    unfold scalarEvents
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero]
    apply congrArg (List.cons _)
    apply List.map_congr_left
    intro n _
    simp [Function.comp_def]
    congr 1
    omega

def measureStoreEvents (base sp scratch : Addr) (index : Nat) : List Event :=
  [measureSiteEvent base sp 0x328 [] (measureByteRange (scratch + BitVec.ofNat 64 (8 + 8 * index)) 8),
    measureSiteEvent base sp 0x32c]

def measureListSetupEvents (base sp countAddr : Addr) : List Event :=
  [measureSiteEvent base sp 0x2d0 (measureByteRange countAddr 8),
    measureSiteEvent base sp 0x2d4, measureSiteEvent base sp 0x2d8, measureSiteEvent base sp 0x2dc]

def measureChildTestEvents (base sp : Addr) : List Event :=
  scalarEvents base sp 0x2e0 2

def measureChildLoadEvents (base sp lengthAddr : Addr) : List Event :=
  [measureSiteEvent base sp 0x2e8 (measureByteRange lengthAddr 8)]

def measureChildAdvanceEvents (base sp countAddr : Addr) : List Event :=
  [measureSiteEvent base sp 0x2f4, measureSiteEvent base sp 0x2f8 (measureByteRange countAddr 8),
    measureSiteEvent base sp 0x2fc, measureSiteEvent base sp 0x300]

def measureChildrenEvents (base sp items scratch : Addr) (start : Nat)
    (records : Array Record) (bytes : ByteArray) : List Nat → Nat → List Event
  | [], _ => measureChildTestEvents base sp
  | i :: rest, sum =>
    let next := sum + subtreeLength records bytes i
    ((measureChildTestEvents base sp ++
      measureChildLoadEvents base sp (scratch + BitVec.ofNat 64 (8 + 8 * i))) ++
      scalarEvents base sp 0x2ec 2) ++
    if wordLimit ≤ next then [] else
      measureChildAdvanceEvents base sp (items + BitVec.ofNat 64 (start + 32 * i + 24)) ++
        measureChildrenEvents base sp items scratch start records bytes rest next

def measureByteLengthEvents (base sp lengthAddress byteAddress : Addr) (length : Nat) (short : Bool) : List Event :=
  measureLeafLoadEvents base sp lengthAddress ++
    (if length = 1 then measureSingletonEvents base sp byteAddress short else []) ++
    if length = 1 && short then [] else
      measureHeaderEvents base sp 0x2a8 (BitVec.ofNat 64 length) ++
      if wordLimit ≤ prefixSize length + length then [] else [measureSiteEvent base sp 0x2cc]

def measureListLengthEvents (base sp items scratch : Addr) (start i : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  let payload := childSum records bytes (i + 1) (i + (recordAt records i).items)
  measureListSetupEvents base sp (items + BitVec.ofNat 64 (start + 32 * i + 24)) ++
    measureChildrenEvents base sp items scratch start records bytes (childrenOf records i) 0 ++
    if payload < wordLimit then measureHeaderEvents base sp 0x304 (BitVec.ofNat 64 payload) else []

def measureRecordEvents (base sp items data scratch : Addr) (start index : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  let record := recordAt records index
  measureDispatchEvents base sp (items + BitVec.ofNat 64 (start + 32 * index)) ++
    match record.kind with
    | .bytes => measureByteLengthEvents base sp
        (items + BitVec.ofNat 64 (start + 32 * index + 16))
        (data + BitVec.ofNat 64 record.offset) record.length (decide (bytes[record.offset]! < 0x80))
    | .list => measureListLengthEvents base sp items scratch start index records bytes

def measureLoopEvents (base sp items data scratch : Addr) (start : Nat)
    (records : Array Record) (bytes : ByteArray) : Nat → List Event
  | 0 => [measureSiteEvent base sp 0x270, measureSiteEvent base sp 0x330, measureSiteEvent base sp 0x334]
  | n + 1 =>
    measureRecordEvents base sp items data scratch start n records bytes ++
    if subtreeLength records bytes n < wordLimit then
      measureStoreEvents base sp scratch n ++ measureLoopEvents base sp items data scratch start records bytes n
    else [measureSiteEvent base sp 0x340, measureSiteEvent base sp 0x344]

end Rlp.ARM64
