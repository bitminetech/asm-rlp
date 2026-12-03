import RlpProofs.RISCV64.EncodeCopyAuthority
import RlpProofs.RISCV64.EncodeShortBody
import RlpProofs.RISCV64.EncodeFetchOnly

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Rlp.Baseline (Placement)
open Rlp.Layout (Call)

theorem encode_copy_finish_operands (n : Nat) (s : CPU) {c : Call} {p : Placement}
    (read : ∀ i < n, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < n, AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    AuthorizedRows c p (encodeCopyFinishTrace n s) := by
  let next := encodeCopyGuard.step s
  have guard := encoder_fetch_row (c := c) (p := p) s encodeCopyGuard rfl
  have readySP (r : Crypto.RISCV64.Reg) : next.reg r = s.reg r :=
    measure_frame_op encodeCopyGuard s r (by change r ∉ ([] : List Crypto.RISCV64.Reg); simp)
  unfold encodeCopyFinishTrace
  split
  · simpa only [List.append_nil] using guard
  · apply guard.append
    apply AuthorizedRows.append
    · apply encode_copy_loop_authority
      · intro i within
        rw [show (encodeCopyGuard.step s).reg 15#5 = s.reg 15#5 from readySP _]
        exact read i within
      · intro i within
        rw [show (encodeCopyGuard.step s).reg 10#5 = s.reg 10#5 from readySP _]
        exact write i within
    · exact encoder_fetch_row _ encodeCopyJoin rfl

theorem EncodeShortPrefix.operands (mode : EncodeShortPrefix) (s : CPU) {c : Call} {p : Placement}
    (output : AccessAuthorized c p (.write (s.reg 10#5) .byte)) :
    AuthorizedRows c p (positionRows s mode.sites) := by
  intro row seen a request
  cases mode <;> simp only [positionRows, EncodeShortPrefix.sites, List.mem_cons, List.not_mem_nil,
    or_false] at seen
  all_goals rcases seen with rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at request
  all_goals try (subst a; exact True.intro)
  all_goals
    rcases request with rfl | rfl
    · exact True.intro
    · simpa [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] using output

theorem encode_short_body_operands (s : CPU) {base : Addr} {c : Call} {p : Placement}
    {n : Nat} (pc : s.pc = Routine.encode.address base + 0x92#64)
    (word : s.reg 14#5 = BitVec.ofNat 64 n)
    (read : ∀ i < n, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < 1+n, AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    AuthorizedRows c p (positionRows s EncodeShortPrefix.bytes.sites ++
      encodeCopyFinishTrace n (applySites s EncodeShortPrefix.bytes.sites)) := by
  have first : AccessAuthorized c p (.write (s.reg 10#5) .byte) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using write 0 (by omega)
  apply (EncodeShortPrefix.bytes.operands s first).append
  apply encode_copy_finish_operands
  · intro i within
    rw [EncodeShortPrefix.bytes.keeps s 15#5 (by decide)]
    exact read i within
  · intro i within
    have cursor := (EncodeShortPrefix.bytes.effects s pc word).2.1
    rw [cursor,encoder_byte_offset_succ]
    exact write (i+1) (by omega)

#print axioms encode_short_body_operands

end Rlp.RISCV64
