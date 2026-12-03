import RlpProofs.ARM64.EncodeSizeEvent

namespace Rlp.ARM64
open Rlp.Baseline (Event)

/-- Native caller frame publication and branch-link, including exactly three STPs. -/
def encodeEntryEvents (base sp frame : Addr) : List Event :=
  [encodeSizeSavePair (base+0x390#64) sp frame, measureEvent (base+0x394#64) frame,
    encodeSizeSavePair (base+0x398#64) frame (frame+16#64),
    encodeSizeSavePair (base+0x39c#64) frame (frame+32#64),
    measureEvent (base+0x3a0#64) frame, measureEvent (base+0x3a4#64) frame,
    measureEvent (base+0x3a8#64) frame, measureEvent (base+0x3ac#64) frame,
    measureEvent (base+0x3b0#64) frame]

/-- The final three loads restore exactly the published words before returning. -/
def encodeExitEvents (base frame : Addr) : List Event :=
  [encodeSizeRestorePair (base+0x518#64) frame (frame+32#64),
    encodeSizeRestorePair (base+0x51c#64) frame (frame+16#64),
    encodeSizeRestorePair (base+0x520#64) frame frame, measureEvent (base+0x524#64) (frame+48#64)]

end Rlp.ARM64
