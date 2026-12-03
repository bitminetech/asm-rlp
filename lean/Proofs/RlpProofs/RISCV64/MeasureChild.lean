import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def measureChildGuard : Op := scalar ⟨.branch .geu 28 7 0x22, 4⟩

def measureChild : List (Nat × Op) :=
  [ (0x78, measureChildGuard)
  , (0x7c, scalar ⟨.slli 29 28 3, 4⟩)
  , (0x80, scalar ⟨.add 29 29 16, 2⟩)
  , (0x82, scalar ⟨.load .double 29 29 0, 4⟩)
  , (0x86, scalar ⟨.add 30 30 29, 2⟩)
  , (0x88, scalar ⟨.branch .ltu 30 29 0x42, 4⟩)
  , (0x8c, scalar ⟨.slli 29 28 5, 4⟩)
  , (0x90, scalar ⟨.add 29 29 13, 2⟩)
  , (0x92, scalar ⟨.load .double 29 29 24, 4⟩)
  , (0x96, scalar ⟨.add 28 28 29, 2⟩)
  , (0x98, scalar ⟨.jump (-0x20#64), 2⟩) ]

theorem measure_child_sites :
    ∀ row ∈ measureChild, Routine.measure.opAt row.1 = some row.2 := by
  have checked : measureChild.all (fun row => decide
      (Routine.measure.opAt row.1 = some row.2)) = true := by decide +kernel
  intro row member
  exact of_decide_eq_true (List.all_eq_true.mp checked row member)

def runMeasureChild (s : CPU) : CPU :=
  measureChild.foldl (fun here row => row.2.step here) s

-- These address identities hold for RV64 word arithmetic regardless of the region's placement.
private theorem child_slot (base : Addr) (index : Nat) :
    (BitVec.ofNat 64 index <<< 3) + (base + 8#64) =
      base + BitVec.ofNat 64 (8 + 8 * index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 8 + (base + BitVec.ofNat 64 8) = _
  rw [← BitVec.ofNat_mul, BitVec.add_comm _ (base + _), BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.mul_comm index]

private theorem child_record (base : Addr) (index : Nat) :
    (BitVec.ofNat 64 index <<< 5) + (base + 24#64) =
      base + BitVec.ofNat 64 (32 * index + 24) := by
  rw [← BitVec.add_assoc, BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 32 + base + BitVec.ofNat 64 24 = _
  rw [← BitVec.ofNat_mul, BitVec.add_comm _ base, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.mul_comm index]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- Exact effect of one non-overflowing child in the list accumulator.
    The stored scratch word and child span come from ABI memory. -/
theorem measure_child_effect (s : CPU) {scratch : Addr} {i stop acc bytesLen recordSpan : Nat}
    (table : s.reg 16#5 = scratch + 8#64)
    (cursor : s.reg 28#5 = BitVec.ofNat 64 i) (limit : s.reg 7#5 = BitVec.ofNat 64 stop)
    (sum : s.reg 30#5 = BitVec.ofNat 64 acc) (beforeEnd : i < stop) (stopFits : stop < 2^64)
    (lenWord : Rlp.Layout.WordAt s.mem.read8 scratch (8 + 8 * i) bytesLen)
    (spanWord : Rlp.Layout.WordAt s.mem.read8 (s.reg 13#5) (32 * i + 24) recordSpan)
    (representable : acc + bytesLen < 2^64) :
    let out := runMeasureChild s
    out.pc = s.pc ∧ out.mem = s.mem ∧
    out.reg 28#5 = BitVec.ofNat 64 (i + recordSpan) ∧
    out.reg 30#5 = BitVec.ofNat 64 (acc + bytesLen) ∧
    (∀ r : Crypto.RISCV64.Reg, r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → out.reg r = s.reg r) := by
  have lt : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 stop) = true := by
    apply decide_eq_true
    change i % (2^64) < stop % (2^64)
    rwa [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt stopFits]
  have noCarry : (BitVec.ofNat 64 (acc + bytesLen)).ult (BitVec.ofNat 64 bytesLen) = false := by
    have lenFit : bytesLen < 2^64 := by omega
    apply decide_eq_false
    change ¬ ((acc + bytesLen) % (2^64) < bytesLen % (2^64))
    rw [Nat.mod_eq_of_lt representable, Nat.mod_eq_of_lt lenFit]
    omega
  have lenRead := Rlp.Layout.read_word_at lenWord
  have spanRead := Rlp.Layout.read_word_at spanWord
  simp only [runMeasureChild, measureChild, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  simp [measureChildGuard, Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, table, cursor, limit, sum,
    lt, noCarry, child_slot, child_record, lenRead, spanRead, BitVec.add_assoc,
    BitVec.ofNat_add_ofNat]
  simp [CPU.reg, CPU.put, CPU.advance]
  intro r r28 r29 r30
  have p28 : r.toNat ≠ 28 := fun eq => r28 (BitVec.eq_of_toNat_eq eq)
  have p29 : r.toNat ≠ 29 := fun eq => r29 (BitVec.eq_of_toNat_eq eq)
  have p30 : r.toNat ≠ 30 := fun eq => r30 (BitVec.eq_of_toNat_eq eq)
  simp [Vector.getElem_set, Ne.symm p28, Ne.symm p29, Ne.symm p30]

/-- Once all children are accumulated, the guard branches to header sizing. -/
theorem measure_child_done (s : CPU) (complete : s.reg 28#5 = s.reg 7#5) :
    let out := measureChildGuard.step s
    out.pc = s.pc + 0x22#64 ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  simp [measureChildGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken,
    complete, BitVec.ult]

def runMeasureChildCarry (s : CPU) : CPU :=
  (measureChild.take 6).foldl (fun here row => row.2.step here) s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- The linked carry guard catches an out-of-range accumulated list payload
    before the child span is fetched or a scratch slot can be written. -/
theorem measure_child_carry (s : CPU) {scratch : Addr} {i stop acc bytesLen : Nat}
    (table : s.reg 16#5 = scratch + 8#64)
    (cursor : s.reg 28#5 = BitVec.ofNat 64 i) (limit : s.reg 7#5 = BitVec.ofNat 64 stop)
    (sum : s.reg 30#5 = BitVec.ofNat 64 acc) (beforeEnd : i < stop) (stopFits : stop < 2^64)
    (lenWord : Rlp.Layout.WordAt s.mem.read8 scratch (8 + 8 * i) bytesLen)
    (accFits : acc < 2^64) (overflows : 2^64 ≤ acc + bytesLen) :
    let out := runMeasureChildCarry s
    out.pc = s.pc + 0x52#64 ∧ out.mem = s.mem := by
  have lt : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 stop) = true := by
    apply decide_eq_true
    change i % (2^64) < stop % (2^64)
    rwa [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt stopFits]
  have wrapped : (BitVec.ofNat 64 (acc + bytesLen)).ult (BitVec.ofNat 64 bytesLen) = true := by
    rw [BitVec.ofNat_add]
    change decide ((BitVec.ofNat 64 acc + BitVec.ofNat 64 bytesLen).toNat <
      (BitVec.ofNat 64 bytesLen).toNat) = true
    apply decide_eq_true
    apply (add_wraps_iff _ _).mpr
    have lenFits : bytesLen < 2^64 := lenWord.1
    change 2^64 ≤ acc % (2^64) + bytesLen % (2^64)
    rwa [Nat.mod_eq_of_lt accFits, Nat.mod_eq_of_lt lenFits]
  have lenRead := Rlp.Layout.read_word_at lenWord
  simp [runMeasureChildCarry, measureChild, measureChildGuard, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Branch.taken, table, cursor, limit, sum, lt, wrapped, child_slot, lenRead,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat]

#print axioms measure_child_done
#print axioms measure_child_carry

#print axioms measure_child_sites
#print axioms measure_child_effect

end Rlp.RISCV64
