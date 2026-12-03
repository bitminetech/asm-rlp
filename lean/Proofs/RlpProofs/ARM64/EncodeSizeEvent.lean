import RlpProofs.ARM64.MeasureEvent

namespace Rlp.ARM64
open Rlp.Baseline (Event)

def encodeSizeSavePair (pc sp addr : Addr) : Event :=
  { measureEvent pc sp with writes := measureByteRange addr 8 ++ measureByteRange (addr + 8#64) 8 }

def encodeSizeRestorePair (pc sp addr : Addr) : Event :=
  measureEvent pc sp (measureByteRange addr 8 ++ measureByteRange (addr + 8#64) 8)

def encodeSizeStore (pc sp out : Addr) : Event :=
  { measureEvent pc sp with writes := measureByteRange out 8 }

def encodeSizeEntryEvents (base sp frame : Addr) : List Event :=
  [encodeSizeSavePair (base + 0x350#64) sp frame, measureEvent (base + 0x354#64) frame,
    encodeSizeSavePair (base + 0x358#64) frame (frame + 16#64),
    measureEvent (base + 0x35c#64) frame, measureEvent (base + 0x360#64) frame,
    measureEvent (base + 0x364#64) frame]

def encodeSizeExitEvents (base sp frame : Addr) : List Event :=
  [encodeSizeRestorePair (base + 0x37c#64) frame (frame + 16#64),
    encodeSizeRestorePair (base + 0x380#64) frame frame, measureEvent (base + 0x384#64) sp]

def encodeSizeCheckEvents (base sp scratch : Addr) : List Event :=
  [measureEvent (base + 0x368#64) sp,
    measureEvent (base + 0x36c#64) sp (measureByteRange (scratch + 8#64) 8),
    measureEvent (base + 0x370#64) sp, measureEvent (base + 0x374#64) sp]

end Rlp.ARM64
