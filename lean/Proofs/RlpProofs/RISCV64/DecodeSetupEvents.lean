import RlpProofs.RISCV64.DecodeSetupBlock
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Rlp.Baseline (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def DecodeSetupBlock.eventSites (input output : Addr) : DecodeSetupBlock → List MeasureEventSite
  | .input => [readSite 0 (input+8),⟨2,[],[]⟩,readSite 4 (input+16),⟨8,[],[]⟩]
  | .capacity => [⟨0xc,[],[]⟩,readSite 0x10 output,⟨0x14,[],[]⟩,⟨0x16,[],[]⟩,⟨0x18,[],[]⟩]
  | .subtract => bareSites [0x1c,0x20]
  | .initialize => bareSites [0x24,0x26,0x28,0x2a]

theorem DecodeSetupBlock.events (b : DecodeSetupBlock) {s : CPU} {base input output : Addr}
    (pc : s.pc = decodeAt base b.offset) (inReg : b = .input → s.reg 10#5 = input)
    (outReg : b = .capacity → s.reg 11#5 = output) :
    blockObservations (positionRows s b.rows) =
      (b.eventSites input output).map (MeasureEventSite.atBase (Routine.decode.address base)) := by
  cases b <;> simp [*,blockObservations,positionRows,DecodeSetupBlock.rows,DecodeSetupBlock.ops,DecodeBlock.sites,
    DecodeSetupBlock.eventSites,DecodeSetupBlock.offset,bareSites,readSite,MeasureEventSite.atBase,stripEvent,
    observation,Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,decodeAt,Crypto.RISCV64.Width.bytes,BitVec.add_assoc] at *

end Rlp.RISCV64
