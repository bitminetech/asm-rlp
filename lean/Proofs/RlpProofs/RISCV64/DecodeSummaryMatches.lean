import RlpProofs.RISCV64.DecodeSummary

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

structure DecodeSummaryMatches (s : CPU) (rows : List (Nat × Op)) (summary : DecodeSummary) : Prop where
  pc : (applySites s rows).pc = summary.next
  mem : (applySites s rows).mem = summary.memory
  gprs : ∀ r, (applySites s rows).reg r = decodeRegister s r summary.changed
  trace : blockObservations (positionRows s rows) = summary.sites.map (MeasureEventSite.atBase s.pc)

end Rlp.RISCV64
