import RlpProofs.ARM64.EncodeCopyControl

namespace Rlp.ARM64
open Rlp.Baseline (Event)

/-- A physical output store does not disclose the value placed in its lanes. -/
def encodeStoreEvent (pc sp address : Addr) (length : Nat) : Event :=
  { measureEvent pc sp with writes := measureByteRange address length }

/-- Events of the two physical transfers, counter decrement and backedge. -/
def EncodeCopyWidth.events (kind : EncodeCopyWidth) (base sp source dest : Addr) : List Event :=
  let pc := base + BitVec.ofNat 64 kind.offset
  [measureEvent pc sp (measureByteRange source kind.size.bytes),
    encodeStoreEvent (pc+4#64) sp dest kind.size.bytes,
    measureEvent (pc+8#64) sp, measureEvent (pc+12#64) sp]

/-- One tail comparison, one copy per byte, followed by the terminal test. -/
def encodeCopyTailEvents (base sp source dest : Addr) : Nat → List Event
  | 0 => [measureEvent (base+0x48c#64) sp]
  | count+1 => measureEvent (base+0x48c#64) sp ::
      (EncodeCopyWidth.byte.events base sp source dest ++
        encodeCopyTailEvents base sp (source+1#64) (dest+1#64) count)

/-- One comparison per word, one copy per full word, then the byte tail. -/
def encodeCopyEvents (base sp source dest : Addr) (count : Nat) : List Event :=
  [measureEvent (base+0x474#64) sp, measureEvent (base+0x478#64) sp] ++
    if count < 8 then encodeCopyTailEvents base sp source dest count
    else EncodeCopyWidth.word.events base sp source dest ++
      encodeCopyEvents base sp (source+8#64) (dest+8#64) (count-8)
termination_by count
decreasing_by omega

end Rlp.ARM64
