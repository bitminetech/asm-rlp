import RlpProofs.RISCV64.MeasureLeaf
import RlpProofs.RISCV64.MeasurePrefix

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Instruction)
open Rlp.Reference Rlp.Layout

def runLeafIfMultiple (s : CPU) : CPU :=
  (measureLowLeaf.take 2).foldl (fun here row => row.2.step here) s

def runLeafIfSingle (s : CPU) : CPU :=
  (measureLowLeaf.take 7).foldl (fun here row => row.2.step here) s

set_option maxRecDepth 32768 in
theorem measure_leaf_multiple (s : CPU) {bytesLen : Nat}
    (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 bytesLen)
    (multiple : bytesLen ≠ 1) :
    let out := runLeafIfMultiple s
    out.pc = s.pc + 0x1e#64 ∧ out.reg 7#5 = BitVec.ofNat 64 bytesLen ∧ out.mem = s.mem := by
  have read := read_word_at lenWord
  have fits : bytesLen < 2^64 := lenWord.1
  have different : BitVec.ofNat 64 bytesLen ≠ 1#64 := by
    intro eq
    apply multiple
    have result := congrArg BitVec.toNat eq
    change bytesLen % 2^64 = 1 at result
    rwa [Nat.mod_eq_of_lt fits] at result
  simp [runLeafIfMultiple, measureLowLeaf, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken,
    one, read, different, BitVec.add_assoc]
  simp [CPU.reg, CPU.put, CPU.advance]

set_option maxRecDepth 32768 in
theorem measure_leaf_high_single (s : CPU) {offset : Nat} (b : BitVec 8)
    (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 1)
    (offWord : WordAt s.mem.read8 (s.reg 17#5) 8 offset)
    (payload : s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 offset) = b)
    (high : 128 ≤ b.toNat) :
    let out := runLeafIfSingle s
    out.pc = s.pc + 0x1e#64 ∧ out.reg 7#5 = 1#64 ∧ out.mem = s.mem := by
  have lenWord' := read_word_at lenWord
  have offsetWord := read_word_at offWord
  have above : (b.zeroExtend 64).ult 128#64 = false := by
    apply decide_eq_false
    change ¬ (b.setWidth 64).toNat < 128
    rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    omega
  have payload' : s.mem.read8 (BitVec.ofNat 64 offset + s.reg 15#5) = b := by rwa [BitVec.add_comm]
  simp [runLeafIfSingle, measureLowLeaf, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, one, lenWord', offsetWord,
    payload', above, BitVec.add_assoc]
  simp [CPU.reg, CPU.put, CPU.advance]

#print axioms measure_leaf_multiple
#print axioms measure_leaf_high_single


def runMeasureLeaf (s : CPU) (single low : Bool) : CPU :=
  if single && low then runMeasureLowLeaf s else
    let start := if single then runLeafIfSingle s else runLeafIfMultiple s
    let sized := HeaderLoop.leaf.addStep (HeaderLoop.leaf.calculate start)
    if sized.pc == s.pc + 0x9a#64 then sized else measureStoreJump.step sized

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
/-- All three linked leaf cases implement the reference's length, including
    the canonical single-byte exemption and overflow before the store. -/
theorem measure_leaf_value (s : CPU) {offset bytesLen : Nat} (data : ByteArray)
    (one : s.reg 6#5 = 1#64)
    (lenWord : WordAt s.mem.read8 (s.reg 17#5) 16 bytesLen)
    (offWord : WordAt s.mem.read8 (s.reg 17#5) 8 offset)
    (selected : bytesLen = 1 →
      s.mem.read8 (s.reg 15#5 + BitVec.ofNat 64 offset) = data[offset]!.toBitVec) :
    let expected := leafLength data offset bytesLen
    let out := runMeasureLeaf s (decide (bytesLen=1)) (decide (data[offset]! < 0x80))
    out.mem = s.mem ∧
    (if wordLimit ≤ expected then out.pc = s.pc + 0x9a#64 else
      out.pc = s.pc + 0x86#64 ∧ out.reg 30#5 = BitVec.ofNat 64 expected) := by
  let sample := data[offset]!.toBitVec
  have sampleLow : sample.toNat < 128 ↔ data[offset]! < 0x80 := Iff.rfl
  let single := decide (bytesLen = 1)
  let low := decide (data[offset]! < 0x80)
  by_cases special : (single && low) = true
  · have len : bytesLen = 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp special).1
    have below : sample.toNat < 128 := sampleLow.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp special).2)
    have calculated := measure_low_leaf_effect s sample one (len ▸ lenWord) offWord (selected len) below
    have prefixEq : leafLength data offset bytesLen = 1 := if_pos special
    have small : ¬ wordLimit ≤ leafLength data offset bytesLen := by rw [prefixEq]; decide
    have step : runMeasureLeaf s single low = runMeasureLowLeaf s := by
      simp only [runMeasureLeaf, if_pos special]
    change (runMeasureLeaf s single low).mem = s.mem ∧ _
    rw [if_neg small]
    refine ⟨(congrArg CPU.mem step).trans calculated.2.2,
      (congrArg CPU.pc step).trans calculated.2.1, ?_⟩
    exact (congrArg (fun t : CPU => t.reg 30#5) step).trans
      (calculated.1.trans (congrArg (BitVec.ofNat 64) prefixEq.symm))
  · let start := if single then runLeafIfSingle s else runLeafIfMultiple s
    have fields : start.pc = s.pc + 0x1e#64 ∧ start.reg 7#5 = BitVec.ofNat 64 bytesLen ∧ start.mem = s.mem := by
      by_cases isSingle : bytesLen = 1
      · have high : 128 ≤ sample.toNat := by
          by_contra lt
          exact special (Bool.and_eq_true_iff.mpr ⟨decide_eq_true isSingle,
            decide_eq_true (sampleLow.mp (by omega))⟩)
        simpa [start, single, isSingle] using
          measure_leaf_high_single s sample one (isSingle ▸ lenWord) offWord (selected isSingle) high
      · simpa [start, single, isSingle] using measure_leaf_multiple s one lenWord isSingle
    let sized := HeaderLoop.leaf.addStep (HeaderLoop.leaf.calculate start)
    obtain ⟨memory, computed, branch⟩ := HeaderLoop.leaf.finish_effect start
    have input : (start.reg 7#5).toNat = bytesLen := by
      rw [fields.2.1]
      exact Nat.mod_eq_of_lt lenWord.1
    have prefixEq : leafLength data offset bytesLen = prefixSize bytesLen + bytesLen := if_neg special
    change sized.mem = start.mem at memory
    change sized.reg 30#5 = BitVec.ofNat 64 (prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat) at computed
    change sized.pc = start.pc + (if wordLimit ≤ prefixSize (start.reg 7#5).toNat + (start.reg 7#5).toNat
      then 0x7c#64 else 0x1c#64) at branch
    rw [input] at computed branch
    change (runMeasureLeaf s single low).mem = _ ∧ _
    have step : runMeasureLeaf s single low =
        (if sized.pc == s.pc + 0x9a#64 then sized else measureStoreJump.step sized) := by
      simp only [runMeasureLeaf, if_neg special]
      rfl
    rw [step, prefixEq]
    by_cases tooBig : wordLimit ≤ prefixSize bytesLen + bytesLen
    · have atCarry : sized.pc = s.pc + 0x9a#64 := by
        rw [branch, if_pos tooBig, fields.1, BitVec.add_assoc]
        rfl
      simp [atCarry, tooBig, memory, fields.2.2]
    · have atJump : sized.pc = s.pc + 0x3a#64 := by
        rw [branch, if_neg tooBig, fields.1, BitVec.add_assoc]
        rfl
      have different : sized.pc ≠ s.pc + 0x9a#64 := by
        rw [atJump]
        intro same
        have eq := congrArg (· - s.pc) same
        simp [BitVec.add_comm, BitVec.add_sub_cancel] at eq
      simp [tooBig, measureStoreJump, Op.step, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
        atJump, BitVec.add_assoc, memory, fields.2.2]
      exact computed

#print axioms measure_leaf_value

end Rlp.RISCV64
