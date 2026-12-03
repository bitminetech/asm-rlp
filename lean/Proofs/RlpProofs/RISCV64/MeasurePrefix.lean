import RlpProofs.RISCV64.MeasureAdd

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Instruction Reg)
open Rlp.Reference

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def HeaderLoop.prepareOffset : HeaderLoop → Nat
  | .leaf => 0x4e
  | .list => 0x9a

def HeaderLoop.payload : HeaderLoop → Reg
  | .leaf => 7
  | .list => 30

def HeaderLoop.limit : HeaderLoop → Reg
  | .leaf => 28
  | .list => 29

def HeaderLoop.setSize (h : HeaderLoop) : Op := scalar ⟨.addi h.size 0 1, 2⟩
def HeaderLoop.setLimit (h : HeaderLoop) : Op := scalar ⟨.addi h.limit 0 56, 4⟩
def HeaderLoop.test (h : HeaderLoop) : Op := scalar ⟨.branch .ltu h.payload h.limit 0x10, 4⟩
def HeaderLoop.copy (h : HeaderLoop) : Op := scalar ⟨.add h.word 0 h.payload, 2⟩

theorem HeaderLoop.setup_sites (h : HeaderLoop) :
    Routine.measure.opAt h.prepareOffset = some h.setSize ∧
    Routine.measure.opAt (h.prepareOffset + 2) = some h.setLimit ∧
    Routine.measure.opAt (h.prepareOffset + 6) = some h.test ∧
    Routine.measure.opAt (h.prepareOffset + 10) = some h.copy := by
  cases h <;> decide +kernel

def HeaderLoop.prepare (h : HeaderLoop) (s : CPU) : CPU :=
  h.test.step (h.setLimit.step (h.setSize.step s))

set_option maxRecDepth 32768 in
theorem HeaderLoop.prepare_effect (h : HeaderLoop) (s : CPU) :
    let out := h.prepare s
    out.reg h.size = 1#64 ∧ out.mem = s.mem ∧
    out.reg h.payload = s.reg h.payload ∧
    out.pc = s.pc + (if (s.reg h.payload).toNat < 56 then 0x16#64 else 10#64) := by
  cases h <;>
    simp [HeaderLoop.prepare, HeaderLoop.setSize, HeaderLoop.setLimit, HeaderLoop.test,
      HeaderLoop.limit, HeaderLoop.payload, HeaderLoop.size, Op.step, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc, BitVec.ult] <;>
    split <;> simp_all

theorem HeaderLoop.copy_effect (h : HeaderLoop) (s : CPU) :
    let out := h.copy.step s
    out.mem = s.mem ∧ out.pc = s.pc + 2#64 ∧
    out.reg h.word = s.reg h.payload ∧ out.reg h.payload = s.reg h.payload ∧ out.reg h.size = s.reg h.size := by
  have zero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  cases h <;> simp [HeaderLoop.copy, HeaderLoop.word, HeaderLoop.payload, HeaderLoop.size, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, zero]

theorem HeaderLoop.iteration_payload (h : HeaderLoop) (s : CPU) :
    (h.iteration s).reg h.payload = s.reg h.payload := by
  cases h <;> simp [HeaderLoop.iteration, HeaderLoop.shift, HeaderLoop.incr, HeaderLoop.branch,
    HeaderLoop.payload, HeaderLoop.word, HeaderLoop.size, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] <;>
    split <;> simp [CPU.reg, CPU.advance, CPU.put]

theorem HeaderLoop.iterations_payload (h : HeaderLoop) (s : CPU) (n : Nat) :
    (h.iterations s n).reg h.payload = s.reg h.payload := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h.iteration_payload (h.iterations s n)).trans ih

def HeaderLoop.calculate (h : HeaderLoop) (s : CPU) : CPU :=
  let tested := h.prepare s
  if (s.reg h.payload).toNat < 56 then tested
  else h.iterations (h.copy.step tested) (1 + (s.reg h.payload).toNat.log2 / 8)

/-- The two linked prefix-quantity calculations agree with RLP's short/long
    size rule, preserving the payload as a word for the addition check. -/
theorem HeaderLoop.calculate_effect (h : HeaderLoop) (s : CPU) :
    let out := h.calculate s
    out.pc = s.pc + 0x16#64 ∧ out.mem = s.mem ∧
    out.reg h.payload = s.reg h.payload ∧
    out.reg h.size = BitVec.ofNat 64 (prefixSize (s.reg h.payload).toNat) := by
  let tested := h.prepare s
  obtain ⟨initial, memory, payload, pc⟩ := h.prepare_effect s
  by_cases short : (s.reg h.payload).toNat < 56
  · simp only [HeaderLoop.calculate, if_pos short]
    refine ⟨by simpa [short] using pc, memory, payload, ?_⟩
    simp [prefixSize, short, initial]
  · let copied := h.copy.step tested
    obtain ⟨copyMem, copyPC, word, copyPayload, stillOne⟩ := h.copy_effect tested
    have sample : copied.reg h.word = s.reg h.payload := word.trans payload
    have one : copied.reg h.size = 1#64 := stillOne.trans initial
    have long : 56 ≤ (copied.reg h.word).toNat := by rw [sample]; omega
    obtain ⟨_, enough, endPC, frame⟩ := h.long_header copied long one
    change (h.iterations copied (1 + (copied.reg h.word).toNat.log2 / 8)).reg h.size = _ at enough
    change (h.iterations copied (1 + (copied.reg h.word).toNat.log2 / 8)).pc = _ at endPC
    change (h.iterations copied (1 + (copied.reg h.word).toNat.log2 / 8)).mem = _ at frame
    rw [sample] at enough endPC frame
    simp only [HeaderLoop.calculate, if_neg short]
    refine ⟨?_, frame.trans (copyMem.trans memory),
      (h.iterations_payload copied _).trans (copyPayload.trans payload), enough⟩
    rw [endPC, copyPC, pc, if_neg short]
    repeat rw [BitVec.add_assoc]
    rfl

#print axioms HeaderLoop.setup_sites
#print axioms HeaderLoop.prepare_effect
#print axioms HeaderLoop.copy_effect
#print axioms HeaderLoop.calculate_effect


/-- Header sizing and the checked addition leave the candidate length in t5.
    A nonrepresentable sum takes the shared overflow branch. -/
theorem HeaderLoop.finish_effect (h : HeaderLoop) (s : CPU) :
    let payload := (s.reg h.payload).toNat
    let length := prefixSize payload + payload
    let out := h.addStep (h.calculate s)
    out.mem = s.mem ∧ out.reg 30#5 = BitVec.ofNat 64 length ∧
    out.pc = s.pc + (if wordLimit ≤ length then BitVec.ofNat 64 (0xca - h.prepareOffset) else 0x1c#64) := by
  let payload := (s.reg h.payload).toNat
  let head := h.calculate s
  obtain ⟨atAdd, unmodified, value, count⟩ := h.calculate_effect s
  obtain ⟨limb, memory⟩ := h.add_carry_effect head
  have next := h.add_carry_pc head
  have word : s.reg h.payload = BitVec.ofNat 64 payload := by
    symm
    exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (s.reg h.payload).isLt)
  have exactPayload : (BitVec.ofNat 64 payload).toNat = payload := Nat.mod_eq_of_lt (s.reg h.payload).isLt
  have headroom : prefixSize payload < 2^64 := by
    by_cases short : payload < 56
    · simp [prefixSize, short]
    · have nonzero : payload ≠ 0 := by omega
      have top : payload < 2^64 := (s.reg h.payload).isLt
      have log : payload.log2 < 64 := (Nat.log2_lt nonzero).mpr top
      simp [prefixSize, short]
      omega
  have sizeValue : (BitVec.ofNat 64 (prefixSize payload)).toNat = prefixSize payload :=
    Nat.mod_eq_of_lt headroom
  refine ⟨memory.trans unmodified, ?_, ?_⟩
  · cases h
    · change head.reg 30#5 = _ at count
      change head.reg 7#5 = _ at value
      change (HeaderLoop.leaf.addStep head).reg 30#5 = head.reg 30#5 + head.reg 7#5 at limb
      rw [limb, count, value, word, ← BitVec.ofNat_add, exactPayload]
    · change head.reg 31#5 = _ at count
      change head.reg 30#5 = _ at value
      change (HeaderLoop.list.addStep head).reg 30#5 = head.reg 30#5 + head.reg 31#5 at limb
      rw [limb, count, value, word, ← BitVec.ofNat_add, Nat.add_comm, exactPayload]
  · cases h
    · change head.reg 30#5 = _ at count
      change head.reg 7#5 = _ at value
      change (HeaderLoop.leaf.addStep head).pc =
        head.pc + (if 2^64 ≤ (head.reg 30#5).toNat + (head.reg 7#5).toNat then 0x66#64 else 6#64) at next
      change head.pc = _ at atAdd
      rw [next, atAdd, count, value, sizeValue]
      change s.pc + 22#64 + (if wordLimit ≤ prefixSize payload + payload then 0x66#64 else 6#64) =
        s.pc + (if wordLimit ≤ prefixSize payload + payload then 0x7c#64 else 28#64)
      split <;> rw [BitVec.add_assoc] <;> rfl
    · change head.reg 31#5 = _ at count
      change head.reg 30#5 = _ at value
      change (HeaderLoop.list.addStep head).pc =
        head.pc + (if 2^64 ≤ (head.reg 30#5).toNat + (head.reg 31#5).toNat then 0x1a#64 else 6#64) at next
      change head.pc = _ at atAdd
      rw [next, atAdd, count, value, sizeValue, Nat.add_comm payload]
      change s.pc + 22#64 + (if wordLimit ≤ prefixSize payload + payload then 0x1a#64 else 6#64) =
        s.pc + (if wordLimit ≤ prefixSize payload + payload then 0x30#64 else 28#64)
      split <;> rw [BitVec.add_assoc] <;> rfl

#print axioms HeaderLoop.finish_effect

end Rlp.RISCV64
