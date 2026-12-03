import RlpProofs.ARM64.MeasureEvent
import RlpReference.Decode

namespace Rlp.ARM64
open Rlp.Reference
open Rlp.Baseline (Event)

/-- Consecutive scalar instructions of the decoder, all with the same SP. -/
def decodeStraight (pc sp : Addr) : Nat → List Event
  | 0 => []
  | n+1 => measureEvent pc sp :: decodeStraight (pc+4) sp n

def literalGuardEvents (base sp : Addr) (root : Bool) :=
  decodeStraight (base+0x48) sp (if root then 3 else 1)

def literalEvents (base sp : Addr) (root : Bool) (pos stop : Nat) :=
  literalGuardEvents base sp root ++
    (if root && pos+1 != stop then [] else decodeStraight (base+0x54) sp 4)

def shortGuardEvents (pc sp : Addr) (root : Bool) (n left : Nat) :=
  decodeStraight pc sp (if left ≤ n then 3 else if root then 7 else 4)

def singletonEvents (base sp source : Addr) (singleton : Bool) :=
  if singleton then decodeStraight (base+0x88) sp 3 ++ [measureEvent (base+0x94) sp [source]] ++
      decodeStraight (base+0x98) sp 2
  else decodeStraight (base+0x88) sp 2

def classifyEvents (base sp : Addr) (tag : Nat) :=
  decodeStraight (base+0x64) sp 2 ++ (if tag ≤ 0xb7 then [] else
    decodeStraight (base+0xac) sp 2 ++ (if tag ≤ 0xbf then [] else decodeStraight (base+0xc0) sp 2))

def longGuardEvents (base sp addr : Addr) (width left : Nat) :=
  if left ≤ width then decodeStraight (base+0xf4) sp 2 else
    decodeStraight (base+0xf4) sp 3 ++ [measureEvent (base+0x100) sp [addr],measureEvent (base+0x104) sp]

def longExtentEvents (base sp : Addr) (root : Bool) (len capacity : Nat) :=
  decodeStraight (base+0x140) sp (if capacity < len then 2 else if root then 4 else 3)

def longPayloadEvents (base sp : Addr) (k : Kind) (len : Nat) :=
  decodeStraight (base+0x150) sp (if len < 56 then 2 else if k = .bytes then 5 else 4)

def digitEvents (base sp addr : Addr) :=
  [measureEvent (base+0x114) sp, measureEvent (base+0x118) sp [addr]] ++ decodeStraight (base+0x11c) sp 3

def lengthEvents (base sp source : Addr) : Nat → Nat → List Event
  | _,0 => []
  | pos,n+1 => digitEvents base sp (source+BitVec.ofNat 64 pos) ++ lengthEvents base sp source (pos+1) n

def startEvents (base sp encoded : Addr) :=
  [measureEvent base sp (measureByteRange (encoded+8) 8),measureEvent (base+4) sp,
   measureEvent (base+8) sp (measureByteRange (encoded+16) 8),measureEvent (base+12) sp]

def tableStartEvents (base sp items : Addr) :=
  [measureEvent (base+0x10) sp,measureEvent (base+0x14) sp (measureByteRange items 8)]

def entryEvents (base sp encoded items : Addr) :=
  (startEvents base sp encoded ++ tableStartEvents base sp items) ++ decodeStraight (base+0x18) sp 8

end Rlp.ARM64
