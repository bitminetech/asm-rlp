import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg)

inductive HeaderLoop where
  | leaf | list

def HeaderLoop.offset : HeaderLoop → Nat
  | .leaf => 0x5a
  | .list => 0xa6

def HeaderLoop.word : HeaderLoop → Reg
  | .leaf => 28
  | .list => 29

def HeaderLoop.size : HeaderLoop → Reg
  | .leaf => 30
  | .list => 31

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def HeaderLoop.shift (h : HeaderLoop) : Op :=
  scalar ⟨.srli h.word h.word 8, 4⟩

def HeaderLoop.incr (h : HeaderLoop) : Op :=
  scalar ⟨.addi h.size h.size 1, 2⟩

def HeaderLoop.branch (h : HeaderLoop) : Op :=
  scalar ⟨.branch .ne h.word 0 (-6#64), 4⟩

theorem HeaderLoop.sites (h : HeaderLoop) :
    Routine.measure.opAt h.offset = some h.shift ∧
    Routine.measure.opAt (h.offset + 4) = some h.incr ∧
    Routine.measure.opAt (h.offset + 6) = some h.branch := by
  cases h <;> decide +kernel

def HeaderLoop.iteration (h : HeaderLoop) (s : CPU) : CPU :=
  h.branch.step (h.incr.step (h.shift.step s))

/-- The linked loop examines progressively shorter suffixes of the length
    word and increments the prefix byte count once per shift. -/
theorem HeaderLoop.effect (h : HeaderLoop) (s : CPU) :
    let out := h.iteration s
    out.reg h.word = s.reg h.word >>> 8 ∧
    out.reg h.size = s.reg h.size + 1#64 ∧
    out.pc = (if s.reg h.word >>> 8 = 0#64 then s.pc + 10#64 else s.pc) ∧
    out.mem = s.mem := by
  cases h <;>
    simp [HeaderLoop.iteration, HeaderLoop.shift, HeaderLoop.incr, HeaderLoop.branch,
      HeaderLoop.word, HeaderLoop.size, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
      BitVec.add_assoc] <;> split <;> simp_all

def HeaderLoop.iterations (h : HeaderLoop) (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => h.iteration (h.iterations s n)

theorem HeaderLoop.iterations_effect (h : HeaderLoop) (s : CPU) (n : Nat)
    (continues : ∀ j, 0 < j → j < n → s.reg h.word >>> (8*j) ≠ 0#64) :
    let out := h.iterations s n
    out.reg h.word = s.reg h.word >>> (8*n) ∧
    out.reg h.size = s.reg h.size + BitVec.ofNat 64 n ∧
    out.pc = (if n ≠ 0 ∧ s.reg h.word >>> (8*n) = 0#64 then s.pc + 10#64 else s.pc) ∧
    out.mem = s.mem := by
  induction n with
  | zero => simp [HeaderLoop.iterations]
  | succ n ih =>
    obtain ⟨remaining, size, pc, memory⟩ := ih (fun j positive before => continues j positive (by omega))
    let prior := h.iterations s n
    change prior.reg h.word = _ at remaining
    change prior.reg h.size = _ at size
    change prior.pc = _ at pc
    change prior.mem = _ at memory
    have atHead : prior.pc = s.pc := by
      rw [pc, if_neg]
      rintro ⟨nonzero, empty⟩
      exact continues n (Nat.pos_of_ne_zero nonzero) (by omega) empty
    obtain ⟨shifted, count, branch, unchanged⟩ := h.effect prior
    change (h.iteration prior).reg h.word = _ at shifted
    change (h.iteration prior).reg h.size = _ at count
    change (h.iteration prior).pc = _ at branch
    change (h.iteration prior).mem = _ at unchanged
    change (h.iteration prior).reg h.word = _ ∧ (h.iteration prior).reg h.size = _ ∧
      (h.iteration prior).pc = _ ∧ (h.iteration prior).mem = _
    have shiftedExact : prior.reg h.word >>> 8 = s.reg h.word >>> (8*(n+1)) := by
      rw [remaining, ← BitVec.shiftRight_add, Nat.mul_succ]
    refine ⟨shifted.trans shiftedExact, ?_, ?_, unchanged.trans memory⟩
    · rw [count, size, BitVec.add_assoc, BitVec.ofNat_add]
    · rw [branch, shiftedExact, atHead]
      simp

/-- Eight shifts suffice for either linked long-header loop. The final
    prefix count includes the leading marker byte. -/
theorem HeaderLoop.long_header (h : HeaderLoop) (s : CPU)
    (long : 56 ≤ (s.reg h.word).toNat) (initial : s.reg h.size = 1#64) :
    let n := 1 + (s.reg h.word).toNat.log2 / 8
    let out := h.iterations s n
    n ≤ 8 ∧ out.reg h.size = BitVec.ofNat 64 (Rlp.Reference.prefixSize (s.reg h.word).toNat) ∧
    out.pc = s.pc + 10#64 ∧ out.mem = s.mem := by
  let word := s.reg h.word
  let n := 1 + word.toNat.log2 / 8
  obtain ⟨bound, prefixEq, before, done⟩ := header_shifts word long
  have late : word >>> (8*n) = 0#64 := BitVec.eq_of_toNat_eq done
  obtain ⟨_, size, pc, memory⟩ := h.iterations_effect s n
    (fun j _ less zero => before j less (by rw [zero]; rfl))
  refine ⟨bound, ?_, ?_, memory⟩
  · rw [size, initial, prefixEq]
    change BitVec.ofNat 64 1 + BitVec.ofNat 64 n = BitVec.ofNat 64 (1+n)
    exact (BitVec.ofNat_add 1 n).symm
  · rw [pc]
    simp [show s.reg h.word >>> (8*n) = 0#64 from late, n]

#print axioms HeaderLoop.long_header

#print axioms HeaderLoop.sites
#print axioms HeaderLoop.effect

end Rlp.RISCV64
