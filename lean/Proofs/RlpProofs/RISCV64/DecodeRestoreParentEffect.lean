import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem next (s : CPU) :
    (applySites s DecodePart.restoreParent.rows).pc = (DecodePart.restoreParent.summary s).next := by check_decode_field

private theorem memory (s : CPU) :
    (applySites s DecodePart.restoreParent.rows).mem = (DecodePart.restoreParent.summary s).memory := rfl

private def parentAddress := DecodeBlock.sites 0x196
  [.scalar ⟨.slli 29 6 5,4⟩,.scalar ⟨.add 29 29 14,2⟩]

private def parentFields := DecodeBlock.sites 0x19c
  [.scalar ⟨.load .double 5 29 8,4⟩,.scalar ⟨.load .double 30 29 16,4⟩]

private def parentExtent (jump : Addr) := DecodeBlock.sites 0x1a4
  [.scalar ⟨.add 5 5 30,2⟩,.scalar ⟨.jump jump,2⟩]

private theorem address_regs (s : CPU) : ∀ r : Reg, (applySites s parentAddress).reg r =
    if r = 29#5 then (s.reg 6#5 <<< 5) + s.reg 14#5 else s.reg r := by
  unfold parentAddress
  check_decode_field

private theorem field_regs (s : CPU) : ∀ r : Reg, (applySites s parentFields).reg r =
    if r = 30#5 then s.mem.read64 (s.reg 29#5 + 16#64)
    else if r = 5#5 then s.mem.read64 (s.reg 29#5 + 8#64) else s.reg r := by
  unfold parentFields
  check_decode_field

private theorem extent_regs (s : CPU) (jump : Addr) : ∀ r : Reg, (applySites s (parentExtent jump)).reg r =
    if r = 5#5 then s.reg 5#5 + s.reg 30#5 else s.reg r := by
  unfold parentExtent
  check_decode_field

private theorem address_mem (s : CPU) : (applySites s parentAddress).mem = s.mem := rfl

private theorem registers (s : CPU) (r : Reg) :
    (applySites s DecodePart.restoreParent.rows).reg r = decodeRegister s r (DecodePart.restoreParent.summary s).changed := by
  have splitRows : DecodePart.restoreParent.rows = (parentAddress ++ parentFields) ++ parentExtent (-0x34#64) := rfl
  have append (s : CPU) (a b : List (Nat × Op)) : applySites s (a ++ b) = applySites (applySites s a) b :=
    List.foldl_append
  rw [splitRows,append,append,extent_regs]
  simp [field_regs,address_regs,address_mem,DecodePart.summary,decodeRegister,BitVec.add_assoc] <;>
    split <;> simp_all

private theorem events (s : CPU) :
    blockObservations (positionRows s DecodePart.restoreParent.rows) =
      (DecodePart.restoreParent.summary s).sites.map (MeasureEventSite.atBase s.pc) := by check_decode_field

theorem DecodePart.restoreParent_effect (s : CPU) : DecodePart.Realizes .restoreParent s :=
  ⟨next s,memory s,registers s,events s⟩

end Rlp.RISCV64
