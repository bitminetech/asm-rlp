import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def measureLowLeaf : List (Nat × Op) :=
  [ (0x30, scalar ⟨.load .double 7 17 16, 4⟩)
  , (0x34, scalar ⟨.branch .ne 7 6 0x1a, 4⟩)
  , (0x38, scalar ⟨.load .double 28 17 8, 4⟩)
  , (0x3c, scalar ⟨.add 28 28 15, 2⟩)
  , (0x3e, scalar ⟨.load .byte 28 28 0, 4⟩)
  , (0x42, scalar ⟨.addi 29 0 128, 4⟩)
  , (0x46, scalar ⟨.branch .geu 28 29 8, 4⟩)
  , (0x4a, scalar ⟨.addi 30 0 1, 2⟩)
  , (0x4c, scalar ⟨.jump 0x6a, 2⟩) ]

theorem measure_low_leaf_sites :
    ∀ row ∈ measureLowLeaf, Routine.measure.opAt row.1 = some row.2 := by
  have checked : measureLowLeaf.all (fun row => decide
      (Routine.measure.opAt row.1 = some row.2)) = true := by decide +kernel
  intro row member
  exact of_decide_eq_true (List.all_eq_true.mp checked row member)

def runMeasureLowLeaf (s : CPU) : CPU :=
  measureLowLeaf.foldl (fun here row => row.2.step here) s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
/-- The canonical single-low-byte leaf has no header. The linked path
    dispatches straight to the scratch store with the constant length one. -/
theorem measure_low_leaf_effect (s : CPU) {offset : Nat} (b : BitVec 8)
    (one : s.reg 6#5 = 1#64)
    (lenWord : Rlp.Layout.WordAt s.mem.read8 (s.reg 17#5) 16 1)
    (offWord : Rlp.Layout.WordAt s.mem.read8 (s.reg 17#5) 8 offset)
    (payload : s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 offset) = b)
    (low : b.toNat < 128) :
    let out := runMeasureLowLeaf s
    out.reg 30#5 = 1#64 ∧ out.pc = s.pc + 0x86#64 ∧ out.mem = s.mem := by
  have lenWord' := Rlp.Layout.read_word_at lenWord
  have offsetWord := Rlp.Layout.read_word_at offWord
  have below : (b.zeroExtend 64).ult 128#64 = true := by
    apply decide_eq_true
    change (b.setWidth 64).toNat < 128
    rwa [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  have payload' : s.mem.read8 (BitVec.ofNat 64 offset + s.reg 15#5) = b := by
    rwa [BitVec.add_comm]
  simp only [runMeasureLowLeaf, measureLowLeaf, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, one, lenWord',
    offsetWord, payload', below, BitVec.add_assoc]
  simp [CPU.reg, CPU.put, CPU.advance]

#print axioms measure_low_leaf_sites
#print axioms measure_low_leaf_effect

end Rlp.RISCV64
