import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeSizeCapacity : List (Nat × Op) :=
  [ (0x12, scalar ⟨.load .double 5 9 8, 4⟩)
  , (0x16, scalar ⟨.addi 5 5 24, 2⟩)
  , (0x18, scalar ⟨.addi 6 0 24, 2⟩)
  , (0x1a, scalar ⟨.branch .geu 5 6 8, 4⟩) ]

def encodeSizeStore : Op := scalar ⟨.store .double 5 18 0, 4⟩

def encodeSizeOverflowStatus : Op := scalar ⟨.addi 10 0 7, 2⟩

def encodeSizeOverflowJoin : Op := scalar ⟨.jump 6, 2⟩

theorem encode_size_capacity_sites :
    (∀ row ∈ encodeSizeCapacity, Routine.encodeSize.opAt row.1 = some row.2) ∧
    Routine.encodeSize.opAt 0x22 = some encodeSizeStore ∧
    Routine.encodeSize.opAt 0x1e = some encodeSizeOverflowStatus ∧
    Routine.encodeSize.opAt 0x20 = some encodeSizeOverflowJoin := by
  have checked : encodeSizeCapacity.all (fun row => decide
      (Routine.encodeSize.opAt row.1 = some row.2)) = true := by decide +kernel
  exact ⟨fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member), by decide +kernel⟩

def runEncodeSizeCapacity (s : CPU) : CPU :=
  encodeSizeCapacity.foldl (fun here row => row.2.step here) s

set_option maxRecDepth 32768 in
theorem encode_size_capacity_effect (s : CPU) {root : Nat}
    (rootWord : Rlp.Layout.WordAt s.mem.read8 (s.reg 9#5) 8 root) :
    let out := runEncodeSizeCapacity s
    out.pc = s.pc + (if Rlp.Reference.wordLimit ≤ root + 24 then 0xc#64 else 0x10#64) ∧
    out.reg 5#5 = BitVec.ofNat 64 (root + 24) ∧ out.mem = s.mem := by
  have word := Rlp.Layout.read_word_at rootWord
  have rootFits : root < 2^64 := rootWord.1
  have cmp : (BitVec.ofNat 64 (root+24)).ult 24#64 =
      decide (Rlp.Reference.wordLimit ≤ root+24) := by
    rw [BitVec.ofNat_add]
    have sum := add_wraps_iff (BitVec.ofNat 64 root) 24#64
    have bound : (BitVec.ofNat 64 root).toNat = root := Nat.mod_eq_of_lt rootFits
    change _ < 24 ↔ _ at sum
    rw [bound] at sum
    by_cases wrap : Rlp.Reference.wordLimit ≤ root + 24
    · rw [decide_eq_true wrap]
      exact decide_eq_true (sum.mpr wrap)
    · rw [decide_eq_false wrap]
      exact decide_eq_false (fun smaller => wrap (sum.mp smaller))
  simp only [runEncodeSizeCapacity, encodeSizeCapacity, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases carry : Rlp.Reference.wordLimit ≤ root + 24 <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, word,
      BitVec.ofNat_add_ofNat, cmp, carry, BitVec.add_assoc]
  all_goals simp [CPU.reg, CPU.put, CPU.advance]

set_option maxRecDepth 32768 in
theorem encode_size_store_effect (s : CPU) {value : Nat}
    (answer : s.reg 5#5 = BitVec.ofNat 64 value) (fits : value < 2^64) :
    let out := encodeSizeStore.step s
    out.pc = s.pc + 4#64 ∧ out.mem = s.mem.write64 (s.reg 18#5) (BitVec.ofNat 64 value) ∧
      Rlp.Layout.WordAt out.mem.read8 (s.reg 18#5) 0 value := by
  have m : (encodeSizeStore.step s).mem = s.mem.write64 (s.reg 18#5) (BitVec.ofNat 64 value) := by
    simp [encodeSizeStore, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Crypto.RISCV64.Width.store, answer]
  refine ⟨rfl, m, ?_⟩
  rw [m]
  simpa using Rlp.Layout.write_word_at s.mem (s.reg 18#5) 0 value fits

theorem encode_size_overflow_status (s : CPU) :
    let out := encodeSizeOverflowJoin.step (encodeSizeOverflowStatus.step s)
    out.pc = s.pc + 8#64 ∧ out.mem = s.mem ∧ out.reg 10#5 = 7#64 := by
  simp [encodeSizeOverflowJoin, encodeSizeOverflowStatus, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put,
    CPU.advance, BitVec.add_assoc]

#print axioms encode_size_capacity_sites
#print axioms encode_size_capacity_effect
#print axioms encode_size_store_effect
#print axioms encode_size_overflow_status

end Rlp.RISCV64
