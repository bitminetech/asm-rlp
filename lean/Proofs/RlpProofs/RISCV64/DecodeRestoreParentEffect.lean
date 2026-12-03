import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Reg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem next (s : CPU) :
    (applySites s DecodePart.restoreParent.rows).pc = (DecodePart.restoreParent.summary s).next := by check_decode_field

private theorem memory (s : CPU) :
    (applySites s DecodePart.restoreParent.rows).mem = (DecodePart.restoreParent.summary s).memory := by check_decode_field

private theorem registers (s : CPU) (r : Reg) :
    (applySites s DecodePart.restoreParent.rows).reg r = decodeRegister s r (DecodePart.restoreParent.summary s).changed := by
  revert r
  check_decode_field

private theorem events (s : CPU) :
    blockObservations (positionRows s DecodePart.restoreParent.rows) =
      (DecodePart.restoreParent.summary s).sites.map (MeasureEventSite.atBase s.pc) := by check_decode_field

theorem DecodePart.restoreParent_effect (s : CPU) : DecodePart.Realizes .restoreParent s :=
  ⟨next s,memory s,registers s,events s⟩

end Rlp.RISCV64
