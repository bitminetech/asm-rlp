import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg)
open Rlp.Layout

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeRecordGuard : Op := scalar ⟨.branch .geu 12 11 228,4⟩

def encodeRecordSelect : List (Nat × Op) :=
  [ (0x5c, scalar ⟨.slli 13 12 5,4⟩)
  , (0x60, scalar ⟨.add 13 13 9,2⟩)
  , (0x62, scalar ⟨.load .double 5 13 0,4⟩)
  , (0x66, scalar ⟨.addi 6 0 1,2⟩)
  , (0x68, scalar ⟨.branch .ne 5 6 118,4⟩) ]

theorem encode_record_select_sites :
    Routine.encode.opAt 0x58 = some encodeRecordGuard ∧
      ∀ row ∈ encodeRecordSelect, Routine.encode.opAt row.1 = some row.2 := by
  have checked : encodeRecordSelect.all (fun row => decide
      (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact ⟨by decide +kernel, fun row here => of_decide_eq_true (List.all_eq_true.mp checked row here)⟩

private theorem encode_record_guard_fall (s : CPU) (inside : (s.reg 12#5).ult (s.reg 11#5) = true) :
    encodeRecordGuard.step s = s.advance 4 := by
  simp [encodeRecordGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken, inside]

theorem encode_record_guard_done (s : CPU) (finished : (s.reg 12#5).ult (s.reg 11#5) = false) :
    encodeRecordGuard.step s = {s with pc := s.pc + 228#64} := by
  simp [encodeRecordGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken, finished]

private theorem record_offset (start : Addr) (index : Nat) :
    (BitVec.ofNat 64 index <<< 5) + start = start + BitVec.ofNat 64 (32 * index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 32 + start = _
  rw [BitVec.add_comm _ start, ← BitVec.ofNat_mul, Nat.mul_comm index]

private theorem encode_record_select_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x5c#64) :
    ControlPath .encode base s (positionRows s encodeRecordSelect) (applySites s encodeRecordSelect) := by
  apply ControlPath.of_rows _ encode_record_select_sites.2
  intro j whereAt
  change j < 5 at whereAt
  interval_cases j <;>
    simp only [encodeRecordSelect, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil, pc,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private theorem encode_record_select_effect (s : CPU) {i : Nat} (leaf : Bool)
    (cursor : s.reg 12#5 = BitVec.ofNat 64 i)
    (kind : WordAt s.mem.read8 (s.reg 9#5) (32 * i) (if leaf then 1 else 2)) :
    let out := applySites s encodeRecordSelect
    out.reg 13#5 = s.reg 9#5 + BitVec.ofNat 64 (32 * i) ∧
      out.pc = s.pc + (if leaf then 0x10#64 else 0x82#64) ∧ out.mem = s.mem := by
  have value := read_word_at kind
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [applySites, encodeRecordSelect, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  cases leaf <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, cursor,
      record_offset, value, zero, BitVec.add_assoc]
  all_goals simp [CPU.reg, CPU.put, CPU.advance]

theorem encode_record_select (s : CPU) {base : Addr} {i count : Nat} (leaf : Bool)
    (pc : s.pc = Routine.encode.address base + 0x58#64)
    (cursor : s.reg 12#5 = BitVec.ofNat 64 i)
    (numRecords : s.reg 11#5 = BitVec.ofNat 64 count)
    (inside : i < count) (fits : count < 2^64)
    (kind : WordAt s.mem.read8 (s.reg 9#5) (32 * i) (if leaf then 1 else 2)) :
    let next := encodeRecordGuard.step s
    let out := applySites next encodeRecordSelect
    ControlPath .encode base s ([(s,encodeRecordGuard)] ++ positionRows next encodeRecordSelect) out ∧
      out.reg 13#5 = s.reg 9#5 + BitVec.ofNat 64 (32 * i) ∧
      out.pc = Routine.encode.address base + (if leaf then 0x6c#64 else 0xde#64) ∧ out.mem = s.mem ∧
      (∀ r : Reg, r ∉ [5#5,6#5,13#5] → out.reg r = s.reg r) := by
  let next := encodeRecordGuard.step s
  have advance : encodeRecordGuard.step s = s.advance 4 := by
    apply encode_record_guard_fall
    rw [BitVec.ult_eq_decide, cursor, numRecords]
    change decide (i % (2^64) < count % (2^64)) = true
    simp only [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt fits, decide_eq_true inside]
  have atSelect : next.pc = Routine.encode.address base + 0x5c#64 := by
    change (encodeRecordGuard.step s).pc = _
    rw [advance, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl
  have nextReg (r : Reg) : next.reg r = s.reg r := by
    change (encodeRecordGuard.step s).reg r = _
    rw [advance, Crypto.RISCV64.reg_advance]
  have nextMem : next.mem = s.mem := by
    change (encodeRecordGuard.step s).mem = _
    rw [advance, Crypto.RISCV64.memory_advance]
  have stillKind : WordAt next.mem.read8 (next.reg 9#5) (32 * i) (if leaf then 1 else 2) := by
    rwa [nextMem, nextReg]
  obtain ⟨ptr, chosen, mem⟩ := encode_record_select_effect next leaf ((nextReg _).trans cursor) stillKind
  have first : ControlPath .encode base s [(s,encodeRecordGuard)] next :=
    .cons pc encode_record_select_sites.1 (.nil _)
  refine ⟨first.append (encode_record_select_control next atSelect), ?_, ?_, mem.trans nextMem, ?_⟩
  · rwa [nextReg] at ptr
  · rw [chosen, atSelect, BitVec.add_assoc]
    cases leaf <;> rfl
  · intro r unchanged
    apply Eq.trans _ (nextReg r)
    apply measure_frame_rows
    have check : encodeRecordSelect.all (fun row =>
        (measureWrites row.2).all (fun reg => decide (reg ∈ ([5#5,6#5,13#5] : List Reg)))) = true := by
      decide +kernel
    intro row member written
    exact unchanged (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row member) r written))

#print axioms encode_record_select

end Rlp.RISCV64
