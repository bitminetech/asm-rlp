import RlpModels.RISCV64.Instructions
import Proofs.RISCV64.SailChunkRun

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes decodeSequence instructionAt byteLength)

inductive Routine where
  | decode | measure | encodeSize | encode
  deriving DecidableEq

def Routine.offset : Routine → Nat
  | .decode => decodeOffset
  | .measure => measureOffset
  | .encodeSize => encodeSizeOffset
  | .encode => encodeOffset

def Routine.instructions : Routine → List (Array UInt8)
  | .decode => decodeInstructions
  | .measure => measureInstructions
  | .encodeSize => encodeSizeInstructions
  | .encode => encodeInstructions

def Routine.address (r : Routine) (base : Addr) : Addr :=
  base + BitVec.ofNat 64 r.offset

def Routine.sites (r : Routine) : Option (List (Nat × Op)) :=
  decodeSequence decodeChunk Op.width (byteLength r.instructions) 0 r.instructions

def Routine.opAt (r : Routine) (offset : Nat) : Option Op :=
  instructionAt r.sites offset

def Routine.loaded (r : Routine) (base : Addr) (s : CPU) : Prop :=
  CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) (r.address base) r.instructions

def Routine.Certified (r : Routine) : Prop :=
  ∀ (m : Machine) i, DecodeProfile m → i < r.instructions.length →
    ChunkImageDecodeAt project decodeChunk r.instructions m i

def Routine.Valid (r : Routine) : Prop :=
  ∀ bytes ∈ r.instructions, (decodeChunk bytes).any Op.valid = true

theorem Routine.site {r : Routine} {off : Nat} {op : Op} (parsed : r.opAt off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width r.instructions 0 off op) := by
  unfold Routine.opAt instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have exactEntry : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [exactEntry] at present
  exact Crypto.Keccak256.decodedBytes scanned present

/-- An entry in the linked instruction table determines a real Sail fetch and retirement. -/
theorem Routine.stepSail {r : Routine} {base : Addr} {s : CPU} {m : Machine}
    {off : Nat} {op : Op} (site : r.opAt off = some op)
    (pc : s.pc = r.address base + BitVec.ofNat 64 off) (even : s.pc.toNat % 2 = 0)
    (image : r.loaded base s) (place : ChunkCodePlacement r.instructions (r.address base) s.mem)
    (decoded : r.Certified) (valid : r.Valid) (board : ScalarBoard m)
    (view : StateAgrees m s) (memory : OperandMemory s (op.accesses s)) :
    ∃ ast next,
      decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      project (op.width, ast) = some op ∧
      stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  obtain ⟨loc⟩ := Routine.site site
  have live := DecodedBytes.live_chunk loc image
  obtain ⟨packed, footprint⟩ := place.site_fetch loc pc even
  have certificate := decoded m loc.before.length board.decode live.1
  obtain ⟨ast, fetchedDecode, projected⟩ :=
    certified_packed_chunk_fetched loc image pc packed certificate
  have member : loc.bytes ∈ r.instructions :=
    (congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have safe := valid loc.bytes member
  rw [loc.decoded] at safe
  have validOp : op.valid = true := safe
  obtain ⟨next, retired, relates, stable⟩ := Op.retire board view even validOp memory projected
  exact ⟨ast, next, fetchedDecode, projected,
    stepScalar_of_fetch (board.fetch view.regs.pc view.ram footprint) fetchedDecode board.compressed retired,
    relates, stable⟩

#print axioms Routine.stepSail

end Rlp.RISCV64
