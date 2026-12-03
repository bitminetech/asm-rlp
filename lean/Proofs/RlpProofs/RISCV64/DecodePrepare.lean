import RlpProofs.RISCV64.DecodeEmpty
import RlpProofs.RISCV64.ControlPath
import RlpProofs.Word

namespace Rlp.RISCV64

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Rlp.Layout Rlp.Reference

private abbrev scalar (i : Instruction) : Op := .core (.core (.core (.scalar i)))

def decodeOpen : List (Nat × Op) := decodeEmptyPrefix.take 4

def decodeBufferTest : List (Nat × Op) :=
  [(0xc, scalar ⟨.addi 14 11 24,4⟩), (0x10, scalar ⟨.load .double 30 11 0,4⟩),
    (0x14, scalar ⟨.addi 29 0 24,2⟩), (0x16, scalar ⟨.addi 15 0 0,2⟩),
    (0x18, scalar ⟨.branch .ltu 30 29 0xc,4⟩)]

def decodeBufferCount : List (Nat × Op) :=
  [(0x1c, .core (.core (.core (.sub 30 30 29)))), (0x20, scalar ⟨.srli 15 30 5,4⟩)]

def decodeInitialize : List (Nat × Op) :=
  [(0x24, scalar ⟨.addi 16 0 0,2⟩), (0x26, scalar ⟨.addi 17 0 0,2⟩),
    (0x28, scalar ⟨.addi 6 0 (-1#64),2⟩), (0x2a, scalar ⟨.addi 7 0 1,2⟩)]

def decodePrepareRows (bytes : Nat) : List (Nat × Op) :=
  decodeOpen ++ (decodeBufferTest ++ ((if bytes < 24 then [] else decodeBufferCount) ++ decodeInitialize))

theorem decode_prepare_sites (bytes : Nat) :
    ∀ row ∈ decodePrepareRows bytes, Routine.decode.opAt row.1 = some row.2 := by
  have checked : (decodeOpen ++ decodeBufferTest ++ decodeBufferCount ++ decodeInitialize).all
      (fun row => decide (Routine.decode.opAt row.1 = some row.2)) = true := by decide +kernel
  intro row seen
  apply of_decide_eq_true (List.all_eq_true.mp checked row ?_)
  simp only [decodePrepareRows, List.mem_append] at seen ⊢
  by_cases short : bytes < 24
  · simp only [if_pos short, List.not_mem_nil, false_or] at seen
    tauto
  · simp only [if_neg short, List.mem_append] at seen
    tauto

set_option maxRecDepth 32768 in
theorem decode_nonempty_open (s : CPU) {offset count : Nat}
    (inputOffset : WordAt s.mem.read8 (s.reg 10#5) 8 offset)
    (inputCount : WordAt s.mem.read8 (s.reg 10#5) 16 count) (positive : 0 < count) :
    let out := applySites s decodeOpen
    out.pc = s.pc + 0xc#64 ∧ out.reg 12#5 = s.reg 10#5 + BitVec.ofNat 64 offset ∧
      out.reg 5#5 = BitVec.ofNat 64 count ∧ out.reg 11#5 = s.reg 11#5 ∧ out.mem = s.mem ∧
      out.reg 1#5 = s.reg 1#5 := by
  have address := read_word_at inputOffset
  have extent := read_word_at inputCount
  have nz : BitVec.ofNat 64 count ≠ 0#64 := by
    intro impossible
    have value := congrArg BitVec.toNat impossible
    change count % 2^64 = 0 at value
    rw [Nat.mod_eq_of_lt (show count < 2^64 from inputCount.1)] at value
    omega
  have zero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp [decodeOpen, decodeEmptyPrefix, applySites, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, BitVec.add_assoc, BitVec.add_comm
      (BitVec.ofNat 64 offset), address, extent, nz, zero]

set_option maxRecDepth 32768 in
theorem decode_buffer_test_effect (s : CPU) {bytes : Nat}
    (capacity : WordAt s.mem.read8 (s.reg 11#5) 0 bytes) :
    let out := applySites s decodeBufferTest
    out.pc = s.pc + (if bytes < 24 then 0x18#64 else 0x10#64) ∧
      out.reg 14#5 = s.reg 11#5 + 24#64 ∧ out.reg 30#5 = BitVec.ofNat 64 bytes ∧
      out.reg 29#5 = 24#64 ∧ out.reg 15#5 = 0#64 ∧ out.mem = s.mem := by
  have read := read_word_at capacity
  simp only [BitVec.add_zero] at read
  have unsigned : (BitVec.ofNat 64 bytes).ult 24#64 = decide (bytes < 24) := by
    change decide (bytes % (2^64) < 24) = _
    rw [Nat.mod_eq_of_lt (show bytes < 2^64 from capacity.1)]
  have zero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp only [decodeBufferTest, applySites, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases short : bytes < 24 <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, BitVec.add_assoc, read,
      unsigned, short, zero]
  all_goals simp [CPU.reg,CPU.put,CPU.advance]

theorem decode_buffer_count_effect (s : CPU) {bytes : Nat}
    (capacity : s.reg 30#5 = BitVec.ofNat 64 bytes) (header : s.reg 29#5 = 24#64)
    (fits : bytes < 2^64) (enough : 24 ≤ bytes) :
    let out := applySites s decodeBufferCount
    out.pc = s.pc + 8#64 ∧ out.reg 15#5 = BitVec.ofNat 64 (recordsThatFit bytes) ∧ out.mem = s.mem := by
  have result : (BitVec.ofNat 64 bytes - 24#64) >>> 5 = BitVec.ofNat 64 (recordsThatFit bytes) := by
    have diff : BitVec.ofNat 64 bytes - 24#64 = BitVec.ofNat 64 (bytes - 24) := by
      have plus : bytes = (bytes - 24) + 24 := by omega
      conv_lhs => rw [plus]
      rw [BitVec.ofNat_add]
      simpa only [BitVec.ofNat_eq_ofNat] using BitVec.add_sub_cancel (BitVec.ofNat 64 (bytes - 24)) 24#64
    rw [diff]
    apply BitVec.eq_of_toNat_eq
    have lower : bytes - 24 < 2^64 := by omega
    have limit : (bytes - 24) / 32 < 2^64 := by have := Nat.div_le_self (bytes-24) 32; omega
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,recordsThatFit]
    change (bytes-24) % (2^64) / 32 = ((bytes-24)/32) % (2^64)
    rw [Nat.mod_eq_of_lt lower,Nat.mod_eq_of_lt limit]
  simp [decodeBufferCount, applySites, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, capacity, header, result, BitVec.add_assoc]

end Rlp.RISCV64
