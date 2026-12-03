import RlpProofs.RISCV64.EncodePrepareRecords
import RlpProofs.RISCV64.EncodeFrameMemory
import RlpProofs.RISCV64.EncodeMutableOperands

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell)
open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)

private theorem encoder_other_word (mem : Memory) (base : Addr) (off other value : Nat)
    (word : Addr) (above : off < 48) (below : other < 48)
    (disjoint : off+8 ≤ other ∨ other+8 ≤ off)
    (entry : WordAt mem.read8 base off value) :
    WordAt (mem.write64 (base + BitVec.ofNat 64 other) word).read8 base off value := by
  refine ⟨entry.1, fun lane => ?_⟩
  have distance := encoder_small_word_slots base off other lane.val lane.isLt above below disjoint
  exact (read8_of_cell _ (write64_cells_outside _ _ _ _ distance)).trans (entry.2 lane)

theorem encode_output_header_layout (s : CPU) {p : Placement} {out : Region} {root : Nat}
    (pc : s.pc = Routine.encode.address p.code.base + 0x3a#64)
    (offset : s.reg 7#5 = 24#64) (value : s.reg 5#5 = BitVec.ofNat 64 root)
    (ptr : s.reg 20#5 = out.base) (before : Sized s.mem.read8 out)
    (fit : root < wordLimit) (room : 24 + root ≤ out.bytes) :
    Part (applySites s encodeOutputHeader).mem.read8 out 24 root 1 := by
  have effect := (encode_output_header_effect s pc offset).2.2.2
  rw [effect, ptr, value]
  let first := s.mem.write64 (out.base + 8#64) 24#64
  let after := first.write64 (out.base + 16#64) (BitVec.ofNat 64 root)
  have initial : WordAt first.read8 out.base 0 out.bytes :=
    encoder_other_word s.mem out.base 0 8 out.bytes 24#64 (by decide) (by decide) (by decide) before.2.2.2
  have unchanged : WordAt after.read8 out.base 0 out.bytes :=
    encoder_other_word first out.base 0 16 out.bytes _ (by decide) (by decide) (by decide) initial
  have header : WordAt first.read8 out.base 8 24 := write_word_at _ _ _ _ (by decide)
  have pos : WordAt after.read8 out.base 8 24 :=
    encoder_other_word first out.base 8 16 24 _ (by decide) (by decide) (by decide) header
  have len : WordAt after.read8 out.base 16 root := write_word_at _ _ _ _ fit
  exact ⟨⟨before.1,before.2.1,before.2.2.1,unchanged⟩, by decide, by decide,
    by simpa only [Nat.one_mul] using room, pos, len⟩

theorem encode_output_header_authority (s : CPU) {p : Placement} {items data scratch out : Region}
    {io bo root : Nat} {rs : Array Record} {bytes : ByteArray}
    (ptr : s.reg 20#5 = out.base) (before : Sized s.mem.read8 out) (room : 24 + root ≤ out.bytes) :
    AuthorizedRows (.encode items data scratch out io bo rs bytes) p (positionRows s encodeOutputHeader) := by
  let call := Call.encode items data scratch out io bo rs bytes
  have may (offset : Nat) (inside : offset+8 ≤ out.bytes) (aligned : offset % 8 = 0) :
      AccessAuthorized call p (.write (out.base + BitVec.ofNat 64 offset) .double) :=
    encoder_mutable_write (buffer := out) (off := offset) (by simp [call,Call.mutableRegions])
      before.1 inside (encoder_buffer_word_alignment before.1 inside before.2.1 aligned)
  intro row member a used
  simp only [positionRows,encodeOutputHeader,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  all_goals
    simp [Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses] at used
    rcases used with rfl | rfl
    · exact True.intro
    · simp only [Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.reg_advance,
        Crypto.RISCV64.reg_write, ptr]
      first | exact may 8 (by omega) (by decide) | exact may 16 (by omega) (by decide)

#print axioms encode_output_header_layout
#print axioms encode_output_header_authority

end Rlp.RISCV64
