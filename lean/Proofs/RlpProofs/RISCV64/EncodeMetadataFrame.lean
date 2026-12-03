import RlpProofs.RISCV64.EncodeOutputLayout

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Crypto.ARM64.Imported (write64_cells_outside)

private theorem avoid_word (base a : Addr) (outside : ∀ lane < 8, a ≠ base + BitVec.ofNat 64 lane) :
    8 ≤ (a-base).toNat := by
  by_contra overlap
  let lane := (a-base).toNat
  have small : lane < 8 := by omega
  apply outside lane small
  dsimp only [lane]
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]

theorem encode_output_header_exact_frame (s : CPU) {p : Placement} {out : Region}
    (pc : s.pc = Routine.encode.address p.code.base + 0x3a#64)
    (offset : s.reg 7#5 = 24#64) (ptr : s.reg 20#5 = out.base) {a : Addr}
    (notMetadata : ∀ lane < 16, a ≠ out.base + BitVec.ofNat 64 (8+lane)) :
    (applySites s encodeOutputHeader).mem.cells a = s.mem.cells a := by
  have offsetOnly := (encode_output_header_effect s pc offset).2.2.2
  have not8 : 8 ≤ (a-(out.base + 8#64)).toNat := by
    apply avoid_word
    intro lane valid
    rw [BitVec.add_assoc]
    change a ≠ out.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 lane)
    rw [← BitVec.ofNat_add]
    exact notMetadata _ (by omega)
  have not16 : 8 ≤ (a-(out.base + 16#64)).toNat := by
    apply avoid_word
    intro lane valid
    rw [BitVec.add_assoc]
    change a ≠ out.base + (BitVec.ofNat 64 16 + BitVec.ofNat 64 lane)
    rw [← BitVec.ofNat_add]
    rw [show 16 + lane = 8 + (8 + lane) by omega]
    exact notMetadata (8+lane) (by omega)
  rw [offsetOnly,ptr]
  exact (write64_cells_outside _ _ _ _ not16).trans (write64_cells_outside _ _ _ _ not8)

#print axioms encode_output_header_exact_frame

end Rlp.RISCV64
