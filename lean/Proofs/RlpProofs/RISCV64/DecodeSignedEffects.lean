import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64

/-- Prove the register update with a symbolic signed immediate. This keeps
the kernel from reducing the large unsigned representation of a negative
RV64 displacement inside intermediate register vectors. -/
macro "check_decode_signed" immediate:term : tactic =>
  `(tactic|
    (constructor
     all_goals simp only [DecodePart.rows,DecodePart.instructions,DecodePart.summary,DecodePart.offset]
     all_goals try generalize $immediate = delta
     all_goals check_decode_field))

end Rlp.RISCV64
