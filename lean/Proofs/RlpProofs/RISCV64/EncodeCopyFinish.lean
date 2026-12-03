import RlpProofs.RISCV64.EncodeCopyMemory

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeCopyGuard : Op := scalar ⟨.branch .eq 14 0 110,2⟩
def encodeCopyJoin : Op := scalar ⟨.jump 92,2⟩

theorem encode_copy_guard_join_sites :
    Routine.encode.opAt 0xca = some encodeCopyGuard ∧ Routine.encode.opAt 0xdc = some encodeCopyJoin := by
  decide +kernel

private theorem copy_guard_pc (s : CPU) :
    (encodeCopyGuard.step s).pc = s.pc + (if s.reg 14#5 = 0#64 then 110#64 else 2#64) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [encodeCopyGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken, CPU.advance, zero]
  split <;> simp_all

private theorem copy_guard_mem (s : CPU) : (encodeCopyGuard.step s).mem = s.mem := by
  simp [encodeCopyGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  split <;> rfl

/-- The zero-byte guard, complete forward copy and final branch join all use
the linked encoder's actual instruction sites. -/
def encodeCopyFinishTrace (n : Nat) (s : CPU) : List (CPU × Op) :=
  let next := encodeCopyGuard.step s
  [(s,encodeCopyGuard)] ++
    if n = 0 then []
    else encodeCopyRows n next ++ [(runEncodeCopy n next, encodeCopyJoin)]

theorem encode_copy_finish (n : Nat) (s : CPU) {base : Addr}
    (fits : n < 2^64) (count : s.reg 14#5 = BitVec.ofNat 64 n)
    (pc : s.pc = Routine.encode.address base + 0xca#64)
    (separate : ∀ i < n, ∀ j < n, s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j) :
    ∃ rows out, ControlPath .encode base s rows out ∧ rows.length ≤ 2 + 6*n ∧
      out.pc = Routine.encode.address base + 0x138#64 ∧
      out.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 n ∧ out.reg 14#5 = 0#64 ∧
      (∀ r : Reg, r ∉ [5#5,10#5,14#5,15#5] → out.reg r = s.reg r) ∧
      (∀ i < n, out.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i) =
        s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 i)) ∧
      (∀ addr, (∀ i < n, addr ≠ s.reg 10#5 + BitVec.ofNat 64 i) →
        out.mem.cells addr = s.mem.cells addr) ∧ rows = encodeCopyFinishTrace n s := by
  let next := encodeCopyGuard.step s
  have front : ControlPath .encode base s [(s,encodeCopyGuard)] next :=
    .cons pc encode_copy_guard_join_sites.1 (.nil _)
  have unchanged (r : Reg) : next.reg r = s.reg r :=
    measure_frame_op encodeCopyGuard s r (by change r ∉ ([] : List Reg); simp)
  have storeFree : next.mem = s.mem := copy_guard_mem s
  by_cases empty : n = 0
  · subst n
    have one : next.pc = Routine.encode.address base + 0x138#64 := by
      change (encodeCopyGuard.step s).pc = _
      have zero : s.reg 14#5 = 0#64 := count
      rw [copy_guard_pc, if_pos zero, pc, BitVec.add_assoc] <;> rfl
    refine ⟨_, next, front, by change 1 ≤ 2; decide, one, ?_, (unchanged _).trans count,
      fun r _ => unchanged r, ?_, ?_, by simp [encodeCopyFinishTrace]⟩
    · rw [unchanged, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · intro i below
      exact (Nat.not_lt_zero i below).elim
    · intro a _
      rw [storeFree]
  · have nz : s.reg 14#5 ≠ 0#64 := by
      intro word
      have numeric := congrArg BitVec.toNat (count.symm.trans word)
      change n % (2^64) = 0 at numeric
      rw [Nat.mod_eq_of_lt fits] at numeric
      exact empty numeric
    have atCopy : next.pc = Routine.encode.address base + 0xcc#64 := by
      change (encodeCopyGuard.step s).pc = _
      rw [copy_guard_pc, if_neg nz, pc, BitVec.add_assoc] <;> rfl
    obtain ⟨body, completes⟩ := encode_copy_loop_control n next fits ((unchanged _).trans count) atCopy
    rw [if_neg empty] at completes
    let before := runEncodeCopy n next
    let done := encodeCopyJoin.step before
    have returnPath : ControlPath .encode base before [(before,encodeCopyJoin)] done :=
      .cons completes encode_copy_guard_join_sites.2 (.nil _)
    have exit : done.pc = Routine.encode.address base + 0x138#64 := by
      change before.pc + 92#64 = _
      rw [completes, BitVec.add_assoc] <;> rfl
    obtain ⟨dest, _, left, kept⟩ := encode_copy_cursors n next
    have ready := encode_copy_memory n next fits (by
      intro i hi j hj
      simpa only [unchanged] using separate i hi j hj)
    have atReturn (r : Reg) : done.reg r = before.reg r := rfl
    have mem : done.mem = before.mem := rfl
    refine ⟨_, done, front.append (body.append returnPath), ?_, exit, ?_, ?_, ?_, ?_, ?_, by simp [encodeCopyFinishTrace,empty,next,before]⟩
    · simp only [List.length_append, List.length_singleton, encode_copy_rows_count]
      omega
    · rw [atReturn, dest, unchanged]
    · rw [atReturn, left, unchanged, count, BitVec.sub_self]
    · intro r keep
      exact (atReturn r).trans ((kept r keep).trans (unchanged r))
    · intro i valid
      rw [mem, ← unchanged 10#5, ← unchanged 15#5]
      exact (ready.1 i valid).trans (congrArg (fun m => m.read8 (next.reg 15#5 + BitVec.ofNat 64 i)) storeFree)
    · intro a outside
      rw [mem]
      exact (ready.2 a (by simpa only [unchanged] using outside)).trans (congrArg (fun m => m.cells a) storeFree)

#print axioms encode_copy_finish

end Rlp.RISCV64
