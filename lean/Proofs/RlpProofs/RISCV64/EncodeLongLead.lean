import RlpProofs.RISCV64.EncodeLongMarker
import RlpProofs.RISCV64.EncodeMutableOperands
import RlpProofs.RISCV64.EncodeSinglePiece
import RlpProofs.RISCV64.EncodeRegisterFrame

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Rlp.Layout (Call)
open Rlp.Baseline (Placement)

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

theorem EncodeDigitStream.marker_effect (stream : EncodeDigitStream) (s : CPU) {width : Nat}
    (bits : s.reg 7#5 = BitVec.ofNat 64 width) :
    let out := applySites s stream.markerSites
    out.pc = s.pc + 14#64 ∧ out.reg 10#5 = s.reg 10#5 + 1#64 ∧
      out.reg stream.shiftRegister = BitVec.ofNat 64 (8*width) ∧
      out.reg stream.valueRegister = s.reg stream.valueRegister ∧
      out.mem = s.mem.write8 (s.reg 10#5)
        ((BitVec.ofNat 64 width + BitVec.ofNat 64 stream.marker).setWidth 8) := by
  have shifted : BitVec.ofNat 64 width <<< 3 = BitVec.ofNat 64 (8*width) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 width * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm width]
  cases stream <;> simp [applySites, EncodeDigitStream.markerSites, EncodeDigitStream.valueRegister,
    EncodeDigitStream.shiftRegister, EncodeDigitStream.marker, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.store, BitVec.add_assoc]
  all_goals simp [CPU.reg, CPU.put, CPU.advance, show s.regs[7] = _ by simpa [CPU.reg] using bits, shifted]

theorem EncodeDigitStream.marker_authorized (stream : EncodeDigitStream) (s : CPU) {c : Call} {p : Placement}
    (output : AccessAuthorized c p (.write (s.reg 10#5) .byte)) :
    AuthorizedRows c p (positionRows s stream.markerSites) := by
  intro row seen a request
  cases stream <;> simp only [positionRows, EncodeDigitStream.markerSites, List.mem_cons, List.not_mem_nil,
    or_false] at seen
  all_goals
    rcases seen with rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at request
  all_goals try (subst a; exact True.intro)
  all_goals
    rcases request with rfl | rfl
    · exact True.intro
    · simpa [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] using output

theorem EncodeDigitStream.marker_one_byte (stream : EncodeDigitStream) (s : CPU) {width : Nat}
    (bits : s.reg 7#5 = BitVec.ofNat 64 width) :
    EncodePieceMemory (s.reg 10#5) s.mem (applySites s stream.markerSites).mem
      ⟨#[UInt8.ofBitVec ((BitVec.ofNat 64 stream.marker + BitVec.ofNat 64 width).setWidth 8)]⟩ := by
  rw [(stream.marker_effect s bits).2.2.2.2, BitVec.add_comm]
  exact encode_single_piece _ _ _

#print axioms EncodeDigitStream.marker_effect
#print axioms EncodeDigitStream.marker_authorized
#print axioms EncodeDigitStream.marker_one_byte

end Rlp.RISCV64
