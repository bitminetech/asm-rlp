import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

private abbrev scalar (i : Instruction) : Op := .core (.core (.core (.scalar i)))

def encodeLeafLoad : List (Nat × Op) :=
  [ (0x6c, scalar ⟨.load .double 14 13 16,2⟩)
  , (0x6e, scalar ⟨.load .double 15 13 8,2⟩)
  , (0x70, scalar ⟨.add 15 15 18,2⟩)
  , (0x72, scalar ⟨.branch .ne 14 6 24,4⟩) ]

def encodeSingletonCheck : List (Nat × Op) :=
  [ (0x76, scalar ⟨.load .byte 5 15 0,4⟩)
  , (0x7a, scalar ⟨.addi 6 0 128,4⟩)
  , (0x7e, scalar ⟨.branch .geu 5 6 12,4⟩) ]

def encodeSingletonEmit : List (Nat × Op) :=
  [ (0x82, scalar ⟨.store .byte 5 10 0,4⟩)
  , (0x86, scalar ⟨.addi 10 10 1,2⟩)
  , (0x88, scalar ⟨.jump 176,2⟩) ]

def encodeLeafHeaderChoice : List (Nat × Op) :=
  [ (0x8a, scalar ⟨.addi 6 0 56,4⟩)
  , (0x8e, scalar ⟨.branch .geu 14 6 16,4⟩) ]

def encodeByteWidthEnter : List (Nat × Op) :=
  [ (0x9e, scalar ⟨.add 5 0 14,2⟩)
  , (0xa0, scalar ⟨.addi 7 0 0,2⟩) ]

def encodeListLoad : List (Nat × Op) :=
  [ (0xde, scalar ⟨.slli 5 12 3,4⟩)
  , (0xe2, scalar ⟨.add 5 5 19,2⟩)
  , (0xe4, scalar ⟨.load .double 14 5 0,4⟩)
  , (0xe8, scalar ⟨.addi 6 0 56,4⟩)
  , (0xec, scalar ⟨.branch .ltu 6 14 16,4⟩) ]

def encodeRecordAdvance : List (Nat × Op) :=
  [ (0x138, scalar ⟨.addi 12 12 1,2⟩)
  , (0x13a, scalar ⟨.jump (-226#64),2⟩) ]

def encodeRecordFinish : List (Nat × Op) :=
  [ (0x13c, scalar ⟨.addi 10 0 0,2⟩)
  , (0x13e, scalar ⟨.jump 8,2⟩) ]

theorem encode_body_sites :
    ∀ row ∈ encodeLeafLoad ++ encodeSingletonCheck ++ encodeSingletonEmit ++ encodeLeafHeaderChoice ++
      encodeByteWidthEnter ++ encodeListLoad ++ encodeRecordAdvance ++ encodeRecordFinish,
      Routine.encode.opAt row.1 = some row.2 := by
  have checked : (encodeLeafLoad ++ encodeSingletonCheck ++ encodeSingletonEmit ++ encodeLeafHeaderChoice ++
      encodeByteWidthEnter ++ encodeListLoad ++ encodeRecordAdvance ++ encodeRecordFinish).all (fun row =>
      decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)

theorem encode_record_advance_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x138#64) :
    let final := applySites s encodeRecordAdvance
    ControlPath .encode base s (positionRows s encodeRecordAdvance) final ∧
      final.pc = Routine.encode.address base + 0x58#64 ∧
      final.reg 12#5 = s.reg 12#5 + 1#64 ∧ final.mem = s.mem := by
  have linked : ∀ row ∈ encodeRecordAdvance, Routine.encode.opAt row.1 = some row.2 := by
    have checked : encodeRecordAdvance.all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  have trace : ControlPath .encode base s (positionRows s encodeRecordAdvance)
      (applySites s encodeRecordAdvance) := by
    apply ControlPath.of_rows _ linked
    intro j bound
    change j < 2 at bound
    interval_cases j <;>
      simp only [encodeRecordAdvance, List.take_succ_cons, List.take_zero, List.foldl_cons,
        List.foldl_nil, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
        Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl
  refine ⟨trace, ?_, ?_, ?_⟩
  · change (s.pc + 2#64) + (-226#64) = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  · simp only [applySites, encodeRecordAdvance, List.foldl_cons, List.foldl_nil, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step]
    simp [CPU.advance, CPU.reg, CPU.put]
  · simp only [applySites, encodeRecordAdvance, List.foldl_cons, List.foldl_nil, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.advance, CPU.put]

theorem encode_record_finish_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x13c#64) :
    let final := applySites s encodeRecordFinish
    ControlPath .encode base s (positionRows s encodeRecordFinish) final ∧
      final.pc = Routine.encode.address base + 0x146#64 ∧
      final.reg 10#5 = 0#64 ∧ final.mem = s.mem := by
  have linked : ∀ row ∈ encodeRecordFinish, Routine.encode.opAt row.1 = some row.2 := by
    have checked : encodeRecordFinish.all (fun row =>
        decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  refine ⟨ControlPath.of_rows _ linked ?_, ?_, ?_, rfl⟩
  · intro j bound
    change j < 2 at bound
    interval_cases j <;>
      simp only [encodeRecordFinish, List.take_succ_cons, List.take_zero, List.foldl_cons,
        List.foldl_nil, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
        Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl
  · change (s.pc + 2#64) + 8#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  · change ((s.advance 2).put 10 (s.reg 0 + 0)).reg 10#5 = 0#64
    simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_zero, BitVec.zero_add,
      if_neg (show 10#5 ≠ 0 by decide), if_true] <;> rfl

#print axioms encode_record_advance_control
#print axioms encode_record_finish_control

#print axioms encode_body_sites

end Rlp.RISCV64
