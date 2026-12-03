import RlpProofs.ARM64.EncodeSizeCompute
import RlpProofs.ARM64.EncodeSizeMeasured

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

def encodeSizeResultMemory (mem : Arm64.Memory) (out : Addr) : Result Nat → Arm64.Memory
  | .ok size => mem.write64 out (BitVec.ofNat 64 size)
  | .error _ => mem

def encodeSizeResultStatus : Result Nat → Addr
  | .ok _ => 0#64
  | .error why => BitVec.ofNat 64 why.code

def encodeSizeResultEvents (base frame : Addr) (scratch : Region) (out : Addr)
    (records : Array Record) (bytes : ByteArray) : List Rlp.Baseline.Event :=
  if scratch.bytes < scratchSize records.size ∨ wordLimit ≤ subtreeLength records bytes 0 then
    [measureEvent (base + 0x368#64) frame]
  else
    encodeSizeCheckEvents base frame scratch.base ++
      if wordLimit ≤ subtreeLength records bytes 0 + 24 then
        [measureEvent (base + 0x388#64) frame, measureEvent (base + 0x38c#64) frame]
      else [encodeSizeStore (base + 0x378#64) frame out]

private theorem result_branch_nv (s : Arm64.State) (pc : Addr) :
    nonvolatile (s.setPC pc) = nonvolatile s := by cases s; rfl

set_option maxRecDepth 4096 in
/-- The code after the actual nested measurement reaches the common epilogue
with precisely the reference status and output store. -/
theorem encode_size_result {P : Addr → Prop} {base ret out : Addr} {scratch : Region}
    {records : Array Record} {bytes : ByteArray} {s : Arm64.State}
    (nonempty : 0 < records.size) (shape : EncodeSizeMeasureResult scratch records bytes s)
    (pc : s.pc = base + 0x368) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (scratchPtr : s.readReg64 .x19 = scratch.base) (outPtr : s.readReg64 .x20 = out)
    (slotRead : scratchSize records.size ≤ scratch.bytes → s.mem.canRead (scratch.base + 8) 8 = true)
    (outWrite : s.mem.canWrite out 8 = true)
    (slot : scratchSize records.size ≤ scratch.bytes → ∀ lane, lane < 8 → P (scratch.base + 8 + BitVec.ofNat 64 lane))
    (grant : ∀ lane, lane < 8 → P (out + BitVec.ofNat 64 lane)) :
    let result := rlp_encode_size records bytes scratch.bytes
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 6 ∧
      after.pc = base + 0x37c ∧ after.status = .Running ∧ after.sp = s.sp ∧
      after.readReg64 .x0 = encodeSizeResultStatus result ∧
      after.mem = encodeSizeResultMemory s.mem out result ∧
      nonvolatile after = nonvolatile s ∧ after.vregs = s.vregs ∧
      (∀ size, result = .ok size → WordAt (machineMemory after) out 0 size) ∧
      trace = encodeSizeResultEvents base s.sp scratch out records bytes := by
  dsimp only
  by_cases short : scratch.bytes < scratchSize records.size
  · have status : s.readReg64 .x0 = 1#64 := by
      simpa only [EncodeSizeMeasureResult, if_pos short] using shape
    have failure : rlp_encode_size records bytes scratch.bytes = .error .bufferTooSmall := by
      simp [rlp_encode_size, measure_short records bytes scratch.bytes short, bind, Except.bind]
    have nz : s.readReg64 .x0 ≠ 0#64 := status ▸ (by decide : 1#64 ≠ 0#64)
    obtain ⟨event, path, statusEvent⟩ := encode_size_skip_result (ret := ret) pc mapped live code nz
    rw [failure]
    let jump := s.setPC (base + 0x37c)
    have jumpPC : jump.pc = base + 0x37c := by simp only [jump, Arm64.State.setPC]
    refine ⟨jump, [event], path, by simp, jumpPC, live, rfl, status, rfl, result_branch_nv _ _, rfl, ?_, ?_⟩
    · intro size h
      cases h
    · rw [statusEvent, pc, encodeSizeResultEvents, if_pos (.inl short)]
      rfl
  have enough := Nat.le_of_not_gt short
  have sizeResult := encode_size_exact records bytes scratch.bytes enough
  change rlp_encode_size records bytes scratch.bytes =
    (if wordLimit ≤ 24 + subtreeLength records bytes 0 then .error .lengthOverflow
      else .ok (24 + subtreeLength records bytes 0)) at sizeResult
  by_cases above : wordLimit ≤ subtreeLength records bytes 0
  · have status : s.readReg64 .x0 = 7#64 := by
      simpa only [EncodeSizeMeasureResult, if_neg short, if_pos above] using shape
    rw [sizeResult, if_pos (by omega : wordLimit ≤ 24 + subtreeLength records bytes 0)]
    have nz : s.readReg64 .x0 ≠ 0#64 := status ▸ (by decide : 7#64 ≠ 0#64)
    obtain ⟨event, path, statusEvent⟩ := encode_size_skip_result (ret := ret) pc mapped live code nz
    let jump := s.setPC (base + 0x37c)
    have jumpPC : jump.pc = base + 0x37c := by simp only [jump, Arm64.State.setPC]
    refine ⟨jump, [event], path, by simp, jumpPC, live, rfl, status, rfl, result_branch_nv _ _, rfl, ?_, ?_⟩
    · intro size h
      cases h
    · rw [statusEvent, pc, encodeSizeResultEvents, if_pos (.inr above)]
      rfl
  have ⟨ok, lengths⟩ : s.readReg64 .x0 = 0#64 ∧ ScratchSuffix s.mem scratch records bytes 0 := by
    simpa only [EncodeSizeMeasureResult, if_neg short, if_neg above] using shape
  have root : WordAt (machineMemory s) scratch.base 8 (subtreeLength records bytes 0) := by
    simpa only [Nat.mul_zero, Nat.add_zero] using lengths 0 (Nat.le_refl _) nonempty
  by_cases over : wordLimit ≤ subtreeLength records bytes 0 + 24
  · rw [sizeResult, if_pos (by omega : wordLimit ≤ 24 + subtreeLength records bytes 0)]
    obtain ⟨after, trace, path, length, atEpilogue, running, sp, status, memory, regs, vectors, events⟩ :=
      encode_size_compute_overflow pc mapped live code ok scratchPtr root (Nat.lt_of_not_ge above) over (slotRead enough) (slot enough)
    refine ⟨after, trace, path, by omega, atEpilogue, running, sp, status, memory, regs, vectors, ?_, ?_⟩
    · intro size h
      cases h
    · rw [events, encodeSizeResultEvents, if_neg (not_or.mpr ⟨short, above⟩), if_pos over]
  · rw [sizeResult, if_neg (by omega : ¬wordLimit ≤ 24 + subtreeLength records bytes 0)]
    obtain ⟨after, trace, path, length, atEpilogue, running, sp, status, memory, word, regs, vectors, events⟩ :=
      encode_size_compute_success pc mapped live code ok scratchPtr outPtr root
        (Nat.lt_of_not_ge over) (slotRead enough) outWrite (slot enough) grant
    refine ⟨after, trace, path, by omega, atEpilogue, running, sp, status, ?_, regs, vectors, ?_, ?_⟩
    · simpa only [encodeSizeResultMemory, Nat.add_comm 24] using memory
    · intro size h
      cases h
      simpa only [Nat.add_comm 24] using word
    · rw [events, encodeSizeResultEvents, if_neg (not_or.mpr ⟨short, above⟩), if_neg over]

end Rlp.ARM64
