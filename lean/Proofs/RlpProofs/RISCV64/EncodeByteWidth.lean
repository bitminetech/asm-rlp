import RlpProofs.RISCV64.EncodeWidthMath
import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open EthLib.Base.ByteOrder (byteLength byteLength_pos)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeWidthUnit : List (Nat × Op) :=
  [ (0xa2, scalar ⟨.srli 5 5 8,4⟩)
  , (0xa6, scalar ⟨.addi 7 7 1,2⟩)
  , (0xa8, scalar ⟨.branch .ne 5 0 (-6#64),4⟩) ]

theorem encode_width_unit_sites : ∀ row ∈ encodeWidthUnit, Routine.encode.opAt row.1 = some row.2 := by
  have checked : encodeWidthUnit.all (fun row => decide
      (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)

theorem encode_width_unit_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xa2#64) :
    ControlPath .encode base s (positionRows s encodeWidthUnit) (applySites s encodeWidthUnit) := by
  apply ControlPath.of_rows _ encode_width_unit_sites
  intro j bound
  change j < 3 at bound
  interval_cases j <;>
    simp only [encodeWidthUnit, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

private theorem shr_eq_zero (value : Nat) (bound : value < 2^64) :
    (BitVec.ofNat 64 value = 0#64) ↔ value = 0 := by
  constructor
  · intro word
    have h := congrArg BitVec.toNat word
    change value % (2^64) = 0 at h
    rwa [Nat.mod_eq_of_lt bound] at h
  · rintro rfl
    rfl

theorem encode_width_unit_effect (s : CPU) {value : Nat}
    (input : s.reg 5#5 = BitVec.ofNat 64 value) (bound : value < 2^64) :
    let out := applySites s encodeWidthUnit
    out.pc = s.pc + (if value / 256 = 0 then 10#64 else 0#64) ∧
      out.reg 5#5 = BitVec.ofNat 64 (value / 256) ∧ out.reg 7#5 = s.reg 7#5 + 1#64 ∧
      out.mem = s.mem := by
  have shifted := eight_bit_shift value bound
  have smaller : value / 256 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [applySites, encodeWidthUnit, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases finished : value / 256 = 0
  · simp [Crypto.RISCV64.Branch.taken, input, shifted, finished, BitVec.add_assoc, CPU.advance]
    all_goals simp [CPU.reg, CPU.put]
  · have notZero : BitVec.ofNat 64 (value / 256) ≠ 0#64 :=
      fun h => finished ((shr_eq_zero _ smaller).mp h)
    simp [Crypto.RISCV64.Branch.taken, input, shifted, finished, BitVec.add_assoc, CPU.advance]
    all_goals simp [CPU.reg, CPU.put, notZero]

def encodeWidthSteps : Nat → CPU → List (CPU × Op)
  | 0, _ => []
  | n+1, s => positionRows s encodeWidthUnit ++ encodeWidthSteps n (applySites s encodeWidthUnit)

def encodeWidthRun : Nat → CPU → CPU
  | 0, s => s
  | n+1, s => encodeWidthRun n (applySites s encodeWidthUnit)

theorem encode_width_steps_count (n : Nat) (s : CPU) :
    (encodeWidthSteps n s).length = 3*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [encodeWidthSteps, List.length_append, ih]
    have h : (positionRows s encodeWidthUnit).length = 3 := rfl
    omega

theorem encode_width_run (s : CPU) {base : Addr} {value : Nat}
    (pc : s.pc = Routine.encode.address base + 0xa2#64)
    (input : s.reg 5#5 = BitVec.ofNat 64 value) (fits : value < 2^64)
    (nonzero : value ≠ 0) :
    let out := encodeWidthRun (byteLength value) s
    ControlPath .encode base s (encodeWidthSteps (byteLength value) s) out ∧
      out.pc = Routine.encode.address base + 0xac#64 ∧ out.reg 5#5 = 0#64 ∧
      out.reg 7#5 = s.reg 7#5 + BitVec.ofNat 64 (byteLength value) ∧ out.mem = s.mem := by
  generalize letter : byteLength value = n
  induction n generalizing value s with
  | zero => exact False.elim (by have := byteLength_pos nonzero; omega)
  | succ n ih =>
    have hLen : byteLength (value/256) = n := by
      have h := byte_length_after_division value nonzero
      omega
    let next := applySites s encodeWidthUnit
    obtain ⟨nextPC, shr, digits, memory⟩ := encode_width_unit_effect s input fits
    have head := encode_width_unit_control s pc
    change ControlPath .encode base s (encodeWidthSteps (n+1) s) (encodeWidthRun (n+1) s) ∧
      (encodeWidthRun (n+1) s).pc = _ ∧ _ ∧ _ ∧ _
    by_cases done : value / 256 = 0
    · have eqZero : n = 0 := by
        rw [done] at hLen
        exact hLen.symm
      clear hLen
      cases eqZero
      have last : next.pc = Routine.encode.address base + 0xac#64 := by
        change (applySites s encodeWidthUnit).pc = _
        rw [nextPC, if_pos done, pc, BitVec.add_assoc] <;> rfl
      refine ⟨head, last, ?_, ?_, memory⟩
      · change (applySites s encodeWidthUnit).reg 5#5 = _
        rw [shr, done] <;> rfl
      · exact digits
    · have loopPC : next.pc = Routine.encode.address base + 0xa2#64 := by
        change (applySites s encodeWidthUnit).pc = _
        rw [nextPC, if_neg done, BitVec.add_zero, pc]
      have fitNext : value / 256 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits
      obtain ⟨tail, stop, clear, width, unchanged⟩ :=
        ih next loopPC shr fitNext done hLen
      refine ⟨head.append tail, stop, clear, ?_, unchanged.trans memory⟩
      change (encodeWidthRun n next).reg 7#5 = _
      rw [width, digits, BitVec.add_assoc]
      change s.reg 7#5 + (BitVec.ofNat 64 1 + BitVec.ofNat 64 n) = _
      rw [← BitVec.ofNat_add, Nat.add_comm 1 n]

#print axioms encode_width_unit_effect
#print axioms encode_width_run

end Rlp.RISCV64
