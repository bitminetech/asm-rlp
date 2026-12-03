import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Reg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem next (s : CPU) :
    (applySites s DecodePart.publish.rows).pc = (DecodePart.publish.summary s).next := by check_decode_field

private theorem memory (s : CPU) :
    (applySites s DecodePart.publish.rows).mem = (DecodePart.publish.summary s).memory := by check_decode_field

private theorem registers (s : CPU) (r : Reg) :
    (applySites s DecodePart.publish.rows).reg r = decodeRegister s r (DecodePart.publish.summary s).changed := by
  let loaded := (s.advance 2).put 29#5 (s.reg 0#5+24#64)
  change loaded.reg r = if r = 29#5 then 24#64 else s.reg r
  by_cases z : r = 0#5
  · subst r; rfl
  · have nz : r ≠ (0 : Reg) := z
    simp only [loaded,Crypto.RISCV64.reg_put,if_neg nz,Crypto.RISCV64.reg_advance,
      decode_zero_reg,BitVec.zero_add] <;> rfl

private theorem events (s : CPU) :
    blockObservations (positionRows s DecodePart.publish.rows) =
      (DecodePart.publish.summary s).sites.map (MeasureEventSite.atBase s.pc) := by check_decode_field

theorem DecodePart.publish_effect (s : CPU) : DecodePart.Realizes .publish s :=
  ⟨next s,memory s,registers s,events s⟩

end Rlp.RISCV64
