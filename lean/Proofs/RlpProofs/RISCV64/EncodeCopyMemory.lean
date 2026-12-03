import RlpProofs.RISCV64.EncodeCopyLoop
import Proofs.ARM64.ImportedMemory

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside read8_of_cell)

theorem encoder_byte_offset_succ (a : Addr) (i : Nat) :
    (a + 1#64) + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  rw [Nat.add_comm i, BitVec.ofNat_add, BitVec.add_assoc]

theorem encoder_positive_offset_ne_zero (a : Addr) (i : Nat) (positive : i ≠ 0) (small : i < 2^64) :
    a ≠ a + BitVec.ofNat 64 i := by
  intro same
  have cancelled := congrArg (fun x : Addr => (x - a).toNat) same
  change (a - a).toNat = (a + BitVec.ofNat 64 i - a).toNat at cancelled
  rw [BitVec.sub_self, BitVec.add_comm a, BitVec.add_sub_cancel] at cancelled
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt small] at cancelled
  exact positive cancelled.symm

/-- The forward byte-copy body writes exactly the destination interval. Its
source bytes are read from the original memory because the intervals are disjoint. -/
theorem encode_copy_memory (n : Nat) (s : CPU)
    (fits : n < 2^64)
    (separated : ∀ i < n, ∀ j < n,
      s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j) :
    let finished := runEncodeCopy n s
    (∀ i < n, finished.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i) =
      s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 i)) ∧
    (∀ addr, (∀ i < n, addr ≠ s.reg 10#5 + BitVec.ofNat 64 i) →
      finished.mem.cells addr = s.mem.cells addr) := by
  induction n generalizing s with
  | zero =>
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let next := runEncodeCopyUnit s
    let final := runEncodeCopy n next
    obtain ⟨_, dst, _, src, mem⟩ := encode_copy_unit_effect s
    have nextDst : next.reg 10#5 = s.reg 10#5 + 1#64 := dst
    have nextSrc : next.reg 15#5 = s.reg 15#5 + 1#64 := src
    have movedDst (i : Nat) : next.reg 10#5 + BitVec.ofNat 64 i = s.reg 10#5 + BitVec.ofNat 64 (i + 1) := by
      rw [nextDst, encoder_byte_offset_succ]
    have movedSrc (i : Nat) : next.reg 15#5 + BitVec.ofNat 64 i = s.reg 15#5 + BitVec.ofNat 64 (i + 1) := by
      rw [nextSrc, encoder_byte_offset_succ]
    have memory : next.mem = s.mem.write8 (s.reg 10#5) (s.mem.read8 (s.reg 15#5)) := mem
    have further : ∀ i < n, ∀ j < n,
        next.reg 15#5 + BitVec.ofNat 64 i ≠ next.reg 10#5 + BitVec.ofNat 64 j := by
      intro i hi j hj
      rw [movedSrc, movedDst]
      exact separated (i+1) (by omega) (j+1) (by omega)
    obtain ⟨output, frame⟩ := ih next (by omega) further
    refine ⟨?_, ?_⟩
    · intro i bounds
      change final.mem.read8 _ = _
      cases i with
      | zero =>
        rw [show BitVec.ofNat 64 0 = (0#64) from rfl, BitVec.add_zero, BitVec.add_zero]
        have kept : final.mem.cells (s.reg 10#5) = next.mem.cells (s.reg 10#5) := by
          apply frame
          intro j hj
          rw [movedDst]
          exact encoder_positive_offset_ne_zero _ _ (by omega) (by omega)
        rw [read8_of_cell _ kept, memory, read8_write8, if_pos rfl]
      | succ i =>
        have wrote := output i (by omega)
        rw [movedDst i, movedSrc i] at wrote
        rw [wrote, memory, read8_write8]
        have noAlias : s.reg 15#5 + BitVec.ofNat 64 (i + 1) ≠ s.reg 10#5 := by
          have different := separated (i+1) bounds 0 (by omega)
          simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using different
        rw [if_neg noAlias]
    · intro addr outside
      change final.mem.cells addr = _
      have later : ∀ j < n, addr ≠ next.reg 10#5 + BitVec.ofNat 64 j := by
        intro j inside
        rw [movedDst]
        exact outside (j+1) (by omega)
      have earlier : addr ≠ s.reg 10#5 := by
        have avoid := outside 0 (by omega)
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using avoid
      exact (frame addr later).trans (by rw [memory]; exact cells_write8_outside _ _ _ _ earlier)

#print axioms encode_copy_memory

end Rlp.RISCV64
