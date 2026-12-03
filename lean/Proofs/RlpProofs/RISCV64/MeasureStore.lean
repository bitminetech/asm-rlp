import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def measureStore : List (Nat × Op) :=
  [ (0xb6, scalar ⟨.slli 29 14 3, 4⟩)
  , (0xba, scalar ⟨.add 29 29 16, 2⟩)
  , (0xbc, scalar ⟨.store .double 30 29 0, 4⟩)
  , (0xc0, scalar ⟨.jump (-0xa4#64), 2⟩) ]

theorem measure_store_sites :
    ∀ site ∈ measureStore, Routine.measure.opAt site.1 = some site.2 := by
  have checked : measureStore.all (fun site => decide
      (Routine.measure.opAt site.1 = some site.2)) = true := by decide +kernel
  intro site member
  exact of_decide_eq_true (List.all_eq_true.mp checked site member)

def runMeasureStore (s : CPU) : CPU :=
  measureStore.foldl (fun here site => site.2.step here) s

private theorem scratch_slot (scratch : Addr) (index : Nat) :
    (BitVec.ofNat 64 index <<< 3) + (scratch + 8#64) =
      scratch + BitVec.ofNat 64 (8 + 8 * index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 8 + (scratch + BitVec.ofNat 64 8) = _
  rw [← BitVec.ofNat_mul, BitVec.add_comm _ (scratch + _), BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.mul_comm index]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem measure_store_effect (s : CPU) {base scratch : Addr} {index value : Nat}
    (pc : s.pc = Routine.measure.address base + 0xb6#64)
    (table : s.reg 16#5 = scratch + 8#64) (position : s.reg 14#5 = BitVec.ofNat 64 index)
    (length : s.reg 30#5 = BitVec.ofNat 64 value) (fits : value < 2^64) :
    let out := runMeasureStore s
    out.pc = Routine.measure.address base + 0x1c#64 ∧
    out.mem = s.mem.write64 (scratch + BitVec.ofNat 64 (8 + 8 * index)) (BitVec.ofNat 64 value) ∧
    Rlp.Layout.WordAt out.mem.read8 scratch (8 + 8 * index) value := by
  have slot := scratch_slot scratch index
  have fields : (runMeasureStore s).pc = Routine.measure.address base + 0x1c#64 ∧
      (runMeasureStore s).mem = s.mem.write64 (scratch + BitVec.ofNat 64 (8 + 8 * index)) (BitVec.ofNat 64 value) := by
    simp only [runMeasureStore, measureStore, List.foldl_cons, List.foldl_nil, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
    simp [pc, table, position, length, slot, Crypto.RISCV64.Width.store, BitVec.add_assoc]
  exact ⟨fields.1, fields.2, fields.2.symm ▸ Rlp.Layout.write_word_at _ _ _ _ fits⟩

#print axioms measure_store_sites
#print axioms measure_store_effect

end Rlp.RISCV64
