import RlpProofs.RISCV64.EncodeDigitsUnit
import RlpProofs.RISCV64.EncodeCopyMemory

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (cells_write8_outside read8_of_cell read8_write8)

def EncodeDigitStream.run (stream : EncodeDigitStream) : Nat → CPU → CPU
  | 0, s => s
  | n+1, s => stream.run n (stream.runUnit s)

def EncodeDigitStream.rows (stream : EncodeDigitStream) : Nat → CPU → List (CPU × Op)
  | 0, _ => []
  | n+1, s => positionRows s stream.sites ++ stream.rows n (stream.runUnit s)

theorem EncodeDigitStream.rows_count (stream : EncodeDigitStream) (n : Nat) (s : CPU) :
    (stream.rows n s).length = 5*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [EncodeDigitStream.rows, List.length_append, ih]
    have steps : (positionRows s stream.sites).length = 5 := by cases stream <;> rfl
    omega

theorem EncodeDigitStream.loop_control (stream : EncodeDigitStream) (n : Nat) (s : CPU)
    {base : Addr} {value : Nat} (maximum : n ≤ 8) (valueFits : value < 2^64)
    (input : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (amount : s.reg stream.shiftRegister = BitVec.ofNat 64 (8*n))
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 stream.offset) :
    ControlPath .encode base s (stream.rows n s) (stream.run n s) ∧
      (stream.run n s).pc =
        Routine.encode.address base + BitVec.ofNat 64 (stream.offset + if n = 0 then 0 else 16) := by
  induction n generalizing s with
  | zero =>
    exact ⟨.nil s, by simpa only [EncodeDigitStream.run, if_true, Nat.add_zero] using pc⟩
  | succ n ih =>
    let next := stream.runUnit s
    have control := stream.control s pc
    obtain ⟨stepPC, remaining, unchanged, _, _⟩ :=
      stream.unit_effect s valueFits (show n < 8 by omega) input amount
    change ControlPath .encode base s (positionRows s stream.sites ++ stream.rows n next)
      (stream.run n next) ∧ _
    by_cases last : n = 0
    · subst n
      refine ⟨control, ?_⟩
      change next.pc = _
      rw [stepPC, pc, if_pos rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    · have repeatPC : next.pc = Routine.encode.address base + BitVec.ofNat 64 stream.offset := by
        rw [stepPC, if_neg last, BitVec.add_zero, pc]
      obtain ⟨rest, finish⟩ := ih next (by omega) (unchanged.trans input) remaining repeatPC
      exact ⟨control.append rest, by simpa only [if_neg last, Nat.succ_ne_zero] using finish⟩

/-- Each iteration writes one big-endian digit from the unchanged value
register. Starting a stream of width n emits the digit with exponent n-1 first. -/
theorem EncodeDigitStream.loop_memory (stream : EncodeDigitStream) (n : Nat) (s : CPU) {value : Nat}
    (maximum : n ≤ 8) (valueFits : value < 2^64)
    (input : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (amount : s.reg stream.shiftRegister = BitVec.ofNat 64 (8*n)) :
    let final := stream.run n s
    final.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 n ∧
      final.reg stream.shiftRegister = 0#64 ∧ final.reg stream.valueRegister = s.reg stream.valueRegister ∧
      (∀ i < n, final.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i) =
        BitVec.ofNat 8 (value / 256^(n - 1 - i))) ∧
      (∀ addr, (∀ i < n, addr ≠ s.reg 10#5 + BitVec.ofNat 64 i) →
        final.mem.cells addr = s.mem.cells addr) := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_, amount, rfl, ?_, fun _ _ => rfl⟩
    · change s.reg 10#5 = s.reg 10#5 + 0#64
      exact (BitVec.add_zero _).symm
    · intro i inside
      exact (Nat.not_lt_zero i inside).elim
  | succ n ih =>
    let next := stream.runUnit s
    let final := stream.run n next
    obtain ⟨_, count, source, pointer, store⟩ :=
      stream.unit_effect s valueFits (show n < 8 by omega) input amount
    obtain ⟨endPtr, endShift, endValue, written, frame⟩ :=
      ih next (by omega) (source.trans input) count
    have offset (i : Nat) : next.reg 10#5 + BitVec.ofNat 64 i = s.reg 10#5 + BitVec.ofNat 64 (i+1) := by
      rw [pointer, encoder_byte_offset_succ]
    refine ⟨?_, endShift, endValue.trans source, ?_, ?_⟩
    · change final.reg 10#5 = _
      rw [endPtr, offset]
    · intro i inside
      change final.mem.read8 _ = _
      cases i with
      | zero =>
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        have eq : final.mem.cells (s.reg 10#5) = next.mem.cells (s.reg 10#5) := by
          apply frame
          intro j seen
          rw [offset]
          exact encoder_positive_offset_ne_zero _ _ (by omega) (by omega)
        rw [read8_of_cell _ eq, store, read8_write8, if_pos rfl, Nat.add_sub_cancel, Nat.sub_zero]
      | succ i =>
        have digits := written i (by omega)
        rw [offset] at digits
        rw [digits, show n - 1 - i = n + 1 - 1 - (i + 1) by omega]
    · intro addr outside
      change final.mem.cells addr = _
      have avoids : ∀ i < n, addr ≠ next.reg 10#5 + BitVec.ofNat 64 i := by
        intro i seen
        rw [offset]
        exact outside (i+1) (by omega)
      have different : addr ≠ s.reg 10#5 := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by omega)
      exact (frame addr avoids).trans (by rw [store]; exact cells_write8_outside _ _ _ _ different)

#print axioms EncodeDigitStream.loop_control
#print axioms EncodeDigitStream.loop_memory

end Rlp.RISCV64
