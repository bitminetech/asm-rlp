import RlpProofs.RISCV64.EncodeCopyUnit

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)

def encodeCopyRows : Nat → CPU → List (CPU × Op)
  | 0, _ => []
  | n+1, s => positionRows s encodeCopyUnit ++ encodeCopyRows n (runEncodeCopyUnit s)

def runEncodeCopy : Nat → CPU → CPU
  | 0, s => s
  | n+1, s => runEncodeCopy n (runEncodeCopyUnit s)

theorem encode_copy_rows_count (n : Nat) (s : CPU) :
    (encodeCopyRows n s).length = 6*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [encodeCopyRows, List.length_append, ih]
    have unit : (positionRows s encodeCopyUnit).length = 6 := rfl
    omega

private theorem copy_count_successor (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem encode_copy_loop_control (n : Nat) (s : CPU) {base : Addr}
    (fits : n < 2 ^ 64) (counter : s.reg 14#5 = BitVec.ofNat 64 n)
    (pc : s.pc = Routine.encode.address base + 0xcc#64) :
    ControlPath .encode base s (encodeCopyRows n s) (runEncodeCopy n s) ∧
      (runEncodeCopy n s).pc = Routine.encode.address base + (if n = 0 then 0xcc#64 else 0xdc#64) := by
  induction n generalizing s with
  | zero =>
    exact ⟨.nil s, by simpa only [runEncodeCopy, if_true] using pc⟩
  | succ n ih =>
    have linked := encode_copy_unit_control s pc
    let next := runEncodeCopyUnit s
    have eff := encode_copy_unit_effect s
    have remaining : next.reg 14#5 = BitVec.ofNat 64 n := by
      change (runEncodeCopyUnit s).reg 14#5 = _
      rw [eff.2.2.1, counter, copy_count_successor]
    change ControlPath .encode base s
      (positionRows s encodeCopyUnit ++ encodeCopyRows n next) (runEncodeCopy n next) ∧ _
    by_cases empty : n = 0
    · subst n
      have unitEnd : next.pc = Routine.encode.address base + 0xdc#64 := by
        change (runEncodeCopyUnit s).pc = _
        have last : s.reg 14#5 = 1#64 := counter
        rw [eff.1, if_pos last, pc, BitVec.add_assoc] <;> rfl
      exact ⟨linked, unitEnd⟩
    · have again : next.pc = Routine.encode.address base + 0xcc#64 := by
        change (runEncodeCopyUnit s).pc = _
        have neq : s.reg 14#5 ≠ 1#64 := by
          intro same
          have eq := congrArg BitVec.toNat (counter.symm.trans same)
          change (n + 1) % (2^64) = 1 at eq
          rw [Nat.mod_eq_of_lt fits] at eq
          omega
        rw [eff.1, if_neg neq, BitVec.add_zero, pc]
      obtain ⟨rest, done⟩ := ih next (by omega) remaining again
      exact ⟨linked.append rest, by simpa only [if_neg empty, Nat.succ_ne_zero] using done⟩

theorem encode_copy_cursors (n : Nat) (s : CPU) :
    let out := runEncodeCopy n s
    out.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 n ∧
      out.reg 15#5 = s.reg 15#5 + BitVec.ofNat 64 n ∧
      out.reg 14#5 = s.reg 14#5 - BitVec.ofNat 64 n ∧
      (∀ r : Reg, r ∉ [5#5,10#5,14#5,15#5] → out.reg r = s.reg r) := by
  induction n generalizing s with
  | zero => simp [runEncodeCopy]
  | succ n ih =>
    let next := runEncodeCopyUnit s
    obtain ⟨dest, source, remaining, untouched⟩ := ih next
    obtain ⟨_, destNow, countNow, sourceNow, _⟩ := encode_copy_unit_effect s
    have eq : BitVec.ofNat 64 (n+1) = 1#64 + BitVec.ofNat 64 n := by
      rw [Nat.add_comm, BitVec.ofNat_add]
    refine ⟨?_, ?_, ?_, fun r keep => (untouched r keep).trans (encode_copy_unit_preserves _ _ keep)⟩
    · change (runEncodeCopy n next).reg 10#5 = _
      rw [dest, destNow, BitVec.add_assoc, eq]
    · change (runEncodeCopy n next).reg 15#5 = _
      rw [source, sourceNow, BitVec.add_assoc, eq]
    · change (runEncodeCopy n next).reg 14#5 = _
      rw [remaining, countNow, BitVec.sub_sub, eq]

#print axioms encode_copy_loop_control
#print axioms encode_copy_cursors

end Rlp.RISCV64
