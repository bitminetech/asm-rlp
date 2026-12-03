import RlpProofs.RISCV64.ControlPath

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Layout

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeNestedGuard : Op := scalar ⟨.branch .ne 10 0 0x12e,4⟩

def encodeRootCheck : List (Nat × Op) :=
  [ (0x1c, scalar ⟨.load .double 5 19 8,4⟩)
  , (0x20, scalar ⟨.addi 7 0 24,2⟩)
  , (0x22, scalar ⟨.addi 6 5 24,4⟩)
  , (0x26, scalar ⟨.branch .ltu 6 7 0x11e,4⟩) ]

def encodeReadCapacity : List (Nat × Op) :=
  [ (0x2a, scalar ⟨.load .double 6 20 0,4⟩)
  , (0x2e, scalar ⟨.branch .ltu 6 7 0x112,4⟩) ]

def encodeCheckPayloadCapacity : List (Nat × Op) :=
  [ (0x32, .core (.core (.core (.sub 6 6 7))))
  , (0x36, scalar ⟨.branch .ltu 6 5 0x10a,4⟩) ]

def encodeOverflowStatus : Op := scalar ⟨.addi 10 0 7,2⟩
def encodeShortStatus : Op := scalar ⟨.addi 10 0 1,2⟩
def encodeShortJoin : Op := scalar ⟨.jump 4,2⟩

theorem encode_admission_sites :
    Routine.encode.opAt 0x18 = some encodeNestedGuard ∧
    Routine.encode.opAt 0x144 = some encodeOverflowStatus ∧
    Routine.encode.opAt 0x140 = some encodeShortStatus ∧
    Routine.encode.opAt 0x142 = some encodeShortJoin ∧
    ∀ row ∈ encodeRootCheck ++ (encodeReadCapacity ++ encodeCheckPayloadCapacity),
      Routine.encode.opAt row.1 = some row.2 := by
  have checked : (encodeRootCheck ++ (encodeReadCapacity ++ encodeCheckPayloadCapacity)).all
      (fun row => decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun row here => of_decide_eq_true (List.all_eq_true.mp checked row here)⟩

theorem encode_nested_guard_effect (s : CPU) :
    let out := encodeNestedGuard.step s
    out.pc = s.pc + (if s.reg 10#5 = 0#64 then 4#64 else 0x12e#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [encodeNestedGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken, zero, CPU.advance]
  split <;> simp_all

theorem encode_root_check_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x1c#64) :
    ControlPath .encode base s (positionRows s encodeRootCheck) (applySites s encodeRootCheck) := by
  apply ControlPath.of_rows _ (fun row seen => encode_admission_sites.2.2.2.2 row
    (List.mem_append_left _ seen))
  intro i seen
  change i < 4 at seen
  interval_cases i <;>
    simp only [encodeRootCheck, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

theorem encode_capacity_read_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x2a#64) :
    ControlPath .encode base s (positionRows s encodeReadCapacity) (applySites s encodeReadCapacity) := by
  apply ControlPath.of_rows _ (fun row seen => encode_admission_sites.2.2.2.2 row
    (List.mem_append_right _ (List.mem_append_left _ seen)))
  intro i seen
  change i < 2 at seen
  interval_cases i <;>
    simp only [encodeReadCapacity, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

theorem encode_payload_capacity_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x32#64) :
    ControlPath .encode base s (positionRows s encodeCheckPayloadCapacity) (applySites s encodeCheckPayloadCapacity) := by
  apply ControlPath.of_rows _ (fun row seen => encode_admission_sites.2.2.2.2 row
    (List.mem_append_right _ (List.mem_append_right _ seen)))
  intro i seen
  change i < 2 at seen
  interval_cases i <;>
    simp only [encodeCheckPayloadCapacity, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

#print axioms encode_admission_sites
#print axioms encode_nested_guard_effect
#print axioms encode_payload_capacity_control

end Rlp.RISCV64
