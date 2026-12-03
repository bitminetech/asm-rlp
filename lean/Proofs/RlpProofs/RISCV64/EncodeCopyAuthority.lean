import RlpProofs.RISCV64.EncodeCopyMemory
import RlpProofs.RISCV64.ScopedControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Rlp.Baseline (Placement)
open Rlp.Layout

theorem encode_copy_unit_authority (s : CPU) {c : Call} {p : Placement}
    (source : AccessAuthorized c p (.read (s.reg 15#5) .byte))
    (dest : AccessAuthorized c p (.write (s.reg 10#5) .byte)) :
    AuthorizedRows c p (positionRows s encodeCopyUnit) := by
  have destRegister : (encodeCopyUnit[0].2.step s).reg 10#5 = s.reg 10#5 :=
    measure_frame_op encodeCopyUnit[0].2 s 10#5 (by decide)
  intro row seen access member
  simp only [positionRows, encodeCopyUnit, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
      List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals try (subst access; exact True.intro)
  · rcases member with rfl | rfl
    · exact True.intro
    · have zero (a : Addr) : a + (0 : Addr) = a := BitVec.add_zero a
      change AccessAuthorized c p (.read (s.reg 15#5 + (0 : Addr)) .byte)
      rw [zero]
      exact source
  · rcases member with rfl | rfl
    · exact True.intro
    · have zero (a : Addr) : a + (0 : Addr) = a := BitVec.add_zero a
      change AccessAuthorized c p (.write ((encodeCopyUnit[0].2.step s).reg 10#5 + (0 : Addr)) .byte)
      rw [destRegister, zero]
      exact dest

theorem encode_copy_loop_authority (n : Nat) (s : CPU) {c : Call} {p : Placement}
    (read : ∀ i < n, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < n, AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    AuthorizedRows c p (encodeCopyRows n s) := by
  induction n generalizing s with
  | zero =>
    intro row seen
    cases seen
  | succ n ih =>
    intro row seen
    rcases List.mem_append.mp seen with current | later
    · have source := read 0 (by omega)
      have dest := write 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at source dest
      exact encode_copy_unit_authority s source dest row current
    · let next := runEncodeCopyUnit s
      obtain ⟨_, target, _, origin, _⟩ := encode_copy_unit_effect s
      have nextRead : ∀ i < n, AccessAuthorized c p (.read (next.reg 15#5 + BitVec.ofNat 64 i) .byte) := by
        intro i within
        change AccessAuthorized c p (.read ((runEncodeCopyUnit s).reg 15#5 + BitVec.ofNat 64 i) .byte)
        rw [origin, encoder_byte_offset_succ]
        exact read (i+1) (by omega)
      have nextWrite : ∀ i < n, AccessAuthorized c p (.write (next.reg 10#5 + BitVec.ofNat 64 i) .byte) := by
        intro i within
        change AccessAuthorized c p (.write ((runEncodeCopyUnit s).reg 10#5 + BitVec.ofNat 64 i) .byte)
        rw [target, encoder_byte_offset_succ]
        exact write (i+1) (by omega)
      exact ih next nextRead nextWrite row later

#print axioms encode_copy_loop_authority

end Rlp.RISCV64
