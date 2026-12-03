import RlpProofs.RISCV64.DecodeSummaryMatches
import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def guardRows (start : Nat) (bias disp : Addr) := DecodeBlock.sites start
  [.scalar ⟨.addi 30 29 bias,4⟩,.scalar ⟨.branch .geu 30 28 disp,4⟩]

private def guardSummary (s : CPU) (bias disp : Addr) : DecodeSummary :=
  let n := s.reg 29#5 + bias
  ⟨if Crypto.RISCV64.Branch.geu.taken n (s.reg 28#5) then s.pc+(4#64+disp) else s.pc+8#64,
   s.mem,[(30,n)],[⟨0,[],[]⟩,⟨4,[],[]⟩]⟩

private theorem guardMatches (s : CPU) (start : Nat) (bias disp : Addr) :
    DecodeSummaryMatches s (guardRows start bias disp) (guardSummary s bias disp) := by
  unfold guardRows guardSummary
  check_decode_block

theorem DecodePart.shortBytes_effect (s : CPU) : DecodePart.Realizes .shortBytes s := by
  have e := guardMatches s 0x5c (-0x80#64) 0x15e
  exact ⟨e.pc,e.mem,e.gprs,e.trace⟩

theorem DecodePart.shortList_effect (s : CPU) : DecodePart.Realizes .shortList s := by
  have e := guardMatches s 0xa8 (-0xc0#64) 0x112
  exact ⟨e.pc,e.mem,e.gprs,e.trace⟩

end Rlp.RISCV64
