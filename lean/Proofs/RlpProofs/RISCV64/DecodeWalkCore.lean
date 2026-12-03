import RlpProofs.RISCV64.DecodeSummary

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)

def DecodePart.after (part : DecodePart) (s : CPU) := applySites s part.rows

class DecodePart.Checked (part : DecodePart) : Prop where
  realize : ∀ s, part.Realizes s

theorem DecodePart.after_pc (p : DecodePart) [p.Checked] (s : CPU) : (p.after s).pc = (p.summary s).next := (DecodePart.Checked.realize (part := p) s).next
theorem DecodePart.after_reg (p : DecodePart) [p.Checked] (s : CPU) (r : Reg) :
    (p.after s).reg r = decodeRegister s r (p.summary s).changed := (DecodePart.Checked.realize (part := p) s).registers r
theorem DecodePart.after_mem (p : DecodePart) [p.Checked] (s : CPU) : (p.after s).mem = (p.summary s).memory := (DecodePart.Checked.realize (part := p) s).memory

def decodeWalk (s : CPU) : List DecodePart → CPU
  | [] => s
  | p::rest => decodeWalk (p.after s) rest

def decodeRows (s : CPU) : List DecodePart → List (CPU × Op)
  | [] => []
  | p::rest => positionRows s p.rows ++ decodeRows (p.after s) rest

def decodeSites (s : CPU) : List DecodePart → List Rlp.Baseline.Event
  | [] => []
  | p::rest => (p.summary s).sites.map (MeasureEventSite.atBase s.pc) ++ decodeSites (p.after s) rest

def DecodeWalkReady (base : Addr) (s : CPU) : List DecodePart → Prop
  | [] => True
  | p::rest => s.pc = Routine.decode.address base+BitVec.ofNat 64 p.offset ∧ DecodeWalkReady base (p.after s) rest

theorem decode_walk_control {base s path} (ready : DecodeWalkReady base s path) :
    ControlPath .decode base s (decodeRows s path) (decodeWalk s path) := by
  induction path generalizing s with
  | nil => exact .nil _
  | cons p rest ih => exact (p.control s ready.1).append (ih ready.2)

theorem decode_walk_append (s : CPU) (left right : List DecodePart) :
    decodeWalk s (left++right) = decodeWalk (decodeWalk s left) right := by
  induction left generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (p.after s)

theorem DecodeWalkReady.append {base s left right} (a : DecodeWalkReady base s left)
    (b : DecodeWalkReady base (decodeWalk s left) right) : DecodeWalkReady base s (left++right) := by
  induction left generalizing s with
  | nil => exact b
  | cons p ps ih => exact ⟨a.1,ih a.2 b⟩

end Rlp.RISCV64
