import RlpProofs.RISCV64.Images
import RlpProofs.RISCV64.MeasureBounds
import RlpProofs.Word

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Rlp.Reference

private theorem replacePC_reg (s : CPU) (pc : Addr) (r : Crypto.RISCV64.Reg) :
    ({s with pc := pc}).reg r = s.reg r := rfl

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def measurePrelude : List (Nat × Op) :=
  [ (0x0, scalar ⟨.load .double 13 10 8, 2⟩)
  , (0x2, scalar ⟨.add 13 13 10, 2⟩)
  , (0x4, scalar ⟨.load .double 14 10 16, 2⟩)
  , (0x6, scalar ⟨.load .double 15 11 8, 2⟩)
  , (0x8, scalar ⟨.add 15 15 11, 2⟩)
  , (0xa, scalar ⟨.load .double 5 12 0, 4⟩)
  , (0xe, scalar ⟨.slli 6 14 3, 4⟩)
  , (0x12, scalar ⟨.addi 6 6 8, 2⟩)
  , (0x14, scalar ⟨.branch .ltu 5 6 0xb2, 4⟩) ]

theorem measure_prelude_sites :
    ∀ site ∈ measurePrelude, Routine.measure.opAt site.1 = some site.2 := by
  have checked : measurePrelude.all (fun site => decide
      (Routine.measure.opAt site.1 = some site.2)) = true := by decide +kernel
  intro site member
  exact of_decide_eq_true (List.all_eq_true.mp checked site member)

def runMeasurePrelude (s : CPU) : CPU :=
  measurePrelude.foldl (fun here site => site.2.step here) s

set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

/-- The linked prelude loads the ordinary ABI header words and selects the
    scratch refusal site precisely when the advertised buffer is too small. -/
theorem measure_prelude_effect (s : CPU) {offset dataOffset count extent capacity : Nat}
    (itemOff : Rlp.Layout.WordAt s.mem.read8 (s.reg 10) 8 offset)
    (itemCount : Rlp.Layout.WordAt s.mem.read8 (s.reg 10) 16 count)
    (dataOff : Rlp.Layout.WordAt s.mem.read8 (s.reg 11) 8 dataOffset)
    (scratch : Rlp.Layout.WordAt s.mem.read8 (s.reg 12) 0 capacity)
    (header : 24 ≤ offset) (fits : offset + 32 * count ≤ extent) (limit : extent < wordLimit) :
    let next := runMeasurePrelude s
    next.reg 13 = s.reg 10 + BitVec.ofNat 64 offset ∧
    next.reg 14 = BitVec.ofNat 64 count ∧
    next.reg 15 = s.reg 11 + BitVec.ofNat 64 dataOffset ∧
    next.reg 5 = BitVec.ofNat 64 capacity ∧
    next.reg 6 = BitVec.ofNat 64 (scratchSize count) ∧
    next.pc = s.pc + (if capacity < scratchSize count then 0xc6#64 else 0x18#64) ∧
    next.mem = s.mem := by
  have h₁ := Rlp.Layout.read_word_at itemOff
  have h₂ := Rlp.Layout.read_word_at itemCount
  have h₃ := Rlp.Layout.read_word_at dataOff
  have h₄ := Rlp.Layout.read_word_at scratch
  change s.mem.read64 (s.reg 10#5 + 8#64) = _ at h₁
  change s.mem.read64 (s.reg 10#5 + 16#64) = _ at h₂
  change s.mem.read64 (s.reg 11#5 + 8#64) = _ at h₃
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h₄
  obtain ⟨calculated, exactSize⟩ := measure_scratch_word header fits limit
  have comparison : (BitVec.ofNat 64 capacity).ult (BitVec.ofNat 64 (scratchSize count)) =
      decide (capacity < scratchSize count) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    have cap : capacity < 2^64 := scratch.1
    change scratchSize count < 2^64 at exactSize
    rw [Nat.mod_eq_of_lt cap, Nat.mod_eq_of_lt exactSize]
  simp only [runMeasurePrelude, measurePrelude, List.foldl_cons, List.foldl_nil, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases short : capacity < scratchSize count
  all_goals
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, h₁, h₂, h₃, h₄,
      calculated, comparison, short, replacePC_reg, BitVec.add_assoc]
    simp [CPU.reg, CPU.put, CPU.advance, Vector.getElem_set, BitVec.add_comm]

#print axioms measure_prelude_sites
#print axioms measure_prelude_effect

end Rlp.RISCV64
