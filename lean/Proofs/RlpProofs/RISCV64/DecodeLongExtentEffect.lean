import RlpProofs.RISCV64.DecodeSummaryMatches
import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr)

private def extentRows (imm disp : Addr) := DecodeBlock.sites 0x102
  [.sub 10 28 31,.scalar ⟨.addi 10 10 imm,2⟩,.scalar ⟨.branch .ltu 10 30 disp,4⟩]

private def extentResult (s : CPU) (imm disp : Addr) : DecodeSummary :=
  let remaining := s.reg 28#5 - s.reg 31#5
  let space := remaining + imm
  ⟨if Crypto.RISCV64.Branch.ltu.taken space (s.reg 30#5) then s.pc+(6#64+disp) else s.pc+10#64,
   s.mem,[(10,space),(10,remaining)],[⟨0,[],[]⟩,⟨4,[],[]⟩,⟨6,[],[]⟩]⟩

private theorem extentMatches (s : CPU) (imm disp : Addr) :
    DecodeSummaryMatches s (extentRows imm disp) (extentResult s imm disp) := by
  unfold extentRows extentResult
  check_decode_block

theorem DecodePart.payloadExtent_effect (s : CPU) : DecodePart.Realizes .payloadExtent s := by
  have e := extentMatches s (-1#64) 0xb6
  exact ⟨e.pc,e.mem,e.gprs,e.trace⟩

end Rlp.RISCV64
