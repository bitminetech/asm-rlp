import RlpProofs.RISCV64.EncodeAdmissionSites
import RlpProofs.RISCV64.EncodeSizeResult
import RlpReference.Encode

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Reference Rlp.Layout

private theorem natural_ult {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  rw [BitVec.ult_eq_decide]
  change decide (x % (2^64) < y % (2^64)) = _
  simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

set_option maxHeartbeats 650000 in
theorem encode_root_check_effect (s : CPU) {root : Nat}
    (atRoot : WordAt s.mem.read8 (s.reg 19#5) 8 root) :
    let out := applySites s encodeRootCheck
    out.pc = s.pc + (if wordLimit ≤ root + 24 then 0x128#64 else 0xe#64) ∧
      out.reg 5#5 = BitVec.ofNat 64 root ∧ out.reg 7#5 = 24#64 ∧ out.mem = s.mem := by
  have word := read_word_at atRoot
  have rootFits : root < 2^64 := atRoot.1
  have cmp : (BitVec.ofNat 64 root + 24#64).ult 24#64 = decide (wordLimit ≤ root+24) := by
    have overflow := add_wraps_iff (BitVec.ofNat 64 root) 24#64
    change _ < 24 ↔ _ at overflow
    have limit : (BitVec.ofNat 64 root).toNat = root := Nat.mod_eq_of_lt rootFits
    rw [limit] at overflow
    by_cases wraps : wordLimit ≤ root + 24
    · rw [decide_eq_true wraps]
      exact decide_eq_true (overflow.mpr wraps)
    · rw [decide_eq_false wraps]
      exact decide_eq_false (fun small => wraps (overflow.mp small))
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [applySites, encodeRootCheck, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases wraps : wordLimit ≤ root + 24 <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, word, zero, wraps,
      cmp, BitVec.add_assoc, CPU.advance]
  all_goals simp [CPU.reg, CPU.put, cmp, wraps, BitVec.add_assoc]

theorem encode_capacity_read_effect (s : CPU) {capacity : Nat}
    (atSize : WordAt s.mem.read8 (s.reg 20#5) 0 capacity)
    (offsetWord : s.reg 7#5 = 24#64) :
    let out := applySites s encodeReadCapacity
    out.pc = s.pc + (if capacity < 24 then 0x116#64 else 8#64) ∧
      out.reg 6#5 = BitVec.ofNat 64 capacity ∧ out.mem = s.mem := by
  have word : s.mem.read64 (s.reg 20#5) = BitVec.ofNat 64 capacity := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read_word_at atSize
  have cmp : (BitVec.ofNat 64 capacity).ult 24#64 = decide (capacity < 24) :=
    natural_ult (show capacity < 2^64 from atSize.1) (by decide)
  have offset : s.regs[7] = 24#64 := by simpa [CPU.reg] using offsetWord
  simp only [applySites, encodeReadCapacity, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases tight : capacity < 24 <;>
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, word, cmp, tight,
      offsetWord, BitVec.add_assoc, CPU.advance]
  all_goals simp [CPU.reg, CPU.put, offset, cmp, tight, BitVec.add_assoc]

theorem encode_payload_capacity_effect (s : CPU) {capacity root : Nat}
    (capacityBound : capacity < 2^64) (rootBound : root < 2^64) (headerFits : 24 ≤ capacity)
    (capacityWord : s.reg 6#5 = BitVec.ofNat 64 capacity)
    (rootWord : s.reg 5#5 = BitVec.ofNat 64 root)
    (offsetWord : s.reg 7#5 = 24#64) :
    let out := applySites s encodeCheckPayloadCapacity
    out.pc = s.pc + (if capacity < 24 + root then 0x10e#64 else 8#64) ∧ out.mem = s.mem := by
  have subtraction : BitVec.ofNat 64 capacity - 24#64 = BitVec.ofNat 64 (capacity-24) := by
    have full : capacity - 24 + 24 = capacity := by omega
    conv_lhs => rw [← full]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  have cmp : (BitVec.ofNat 64 (capacity-24)).ult (BitVec.ofNat 64 root) =
      decide (capacity < 24+root) := by
    rw [natural_ult (by omega) rootBound]
    simp only [show capacity-24 < root ↔ capacity < 24+root by omega]
  have rawRoot : s.regs[5] = BitVec.ofNat 64 root := by simpa [CPU.reg] using rootWord
  simp only [applySites, encodeCheckPayloadCapacity, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  by_cases tight : capacity < 24 + root <;>
    simp [Crypto.RISCV64.Branch.taken, capacityWord, rootWord, offsetWord, subtraction,
      cmp, tight, BitVec.add_assoc, CPU.advance]
  all_goals simp [CPU.reg, CPU.put, rawRoot, cmp, tight, BitVec.add_assoc]

#print axioms encode_root_check_effect
#print axioms encode_capacity_read_effect
#print axioms encode_payload_capacity_effect

end Rlp.RISCV64
