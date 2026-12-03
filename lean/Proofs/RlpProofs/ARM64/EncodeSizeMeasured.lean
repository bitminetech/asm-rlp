import RlpProofs.ARM64.EncodeSizeStarted
import Proofs.ARM64.ImportedWholeCall

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event Placement)
open Crypto.Baseline (Region Authority)

private theorem encode_size_program_length (base : Addr) : (program base).code.length = imageBytes := by
  change (imageWords.toList.flatMap Arm64.Program.wordToBytesLE).length = imageBytes
  decide +kernel

/-- What the outer wrapper reads from the actual leaf return, including the
root slot only on successful measurement. -/
def EncodeSizeMeasureResult (scratch : Region) (records : Array Record) (bytes : ByteArray)
    (s : Arm64.State) : Prop :=
  if scratch.bytes < scratchSize records.size then s.readReg64 .x0 = 1#64
  else if wordLimit ≤ subtreeLength records bytes 0 then s.readReg64 .x0 = 7#64
  else s.readReg64 .x0 = 0#64 ∧ ScratchSuffix s.mem scratch records bytes 0

/-- The real nested execution preserves the code image and wrapper stack,
retaining read access to the measured slots. -/
theorem encode_size_measured
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {state callee : Arm64.State}
    (entry : Rlp.Baseline.Entry target .encodeSize
      (.encodeSize items data scratch output itemsOffset dataOffset records bytes) p auth state)
    (nested : MeasureCallEntry (p.footprint (.encodeSize items data scratch output itemsOffset dataOffset records bytes))
      p.code.base (p.code.base + 0x368) items data scratch itemsOffset dataOffset records bytes callee) :
    let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
    ∃ final trace, ProtectedPrefix (p.footprint call) p.code.base p.returnAddress callee trace final ∧
      trace.length ≤ 15 + 24 * records.size + 9 * childIterations records records.size ∧
      final.status = .Running ∧ final.pc = p.code.base + 0x368 ∧ final.sp = callee.sp ∧
      nonvolatile final = nonvolatile callee ∧ final.vregs = callee.vregs ∧
      (program p.code.base).CodeLoaded final.mem ∧
      (∀ addr, ¬scratch.Contains addr → final.mem.cells addr = callee.mem.cells addr) ∧
      (∀ addr count, callee.mem.canRead addr count = true → final.mem.canRead addr count = true) ∧
      EncodeSizeMeasureResult scratch records bytes final ∧
      trace = measureCallEvents p.code.base callee.sp items data scratch itemsOffset dataOffset records bytes ∧
      (MeasurePublicWriteEffects (p.footprint call) scratch records bytes callee final trace ∧
        StoredMeasureWords scratch records bytes final trace) ∧
      AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
        scratch.Contains [] trace ∧ callsAndEffects .measure callee trace ∧
      (∀ e ∈ trace, e.sp = callee.sp) := by
  have native : NativeEntry (Call.encodeSize items data scratch output itemsOffset dataOffset records bytes)
      p auth state := entry.2.2.2.2
  obtain ⟨valid, _, _, outside, _, sep, _, _, _⟩ := entry.2.2.1
  have inside (off : Nat) (fits : off < imageBytes) :
      p.code.Contains (p.code.base + BitVec.ofNat 64 off) :=
    caller_region_contains_offset p.code valid off (native.codeSize.symm ▸ fits)
  have different : p.code.base + 0x368 ≠ p.returnAddress := by
    intro wrong
    apply outside
    rw [← wrong]
    exact inside 0x368 (by rw [imageBytes_eq]; decide)
  have apart : scratch.Disjoint p.code :=
    sep.2 scratch (by simp [Call.mutableRegions]) p.code (by simp)
  have retainCode {final : Arm64.State}
      (cells : ∀ addr, ¬scratch.Contains addr → final.mem.cells addr = callee.mem.cells addr) :
      (program p.code.base).CodeLoaded final.mem := by
    apply codeLoaded_of_cells nested.loaded
    intro i hi
    have inImage : i < imageBytes := (encode_size_program_length p.code.base) ▸ hi
    apply cells
    intro inScratch
    exact apart _ ⟨inScratch, inside i inImage⟩
  by_cases short : scratch.bytes < scratchSize records.size
  · obtain ⟨final, trace, path, count, live, pc, status, sp, regs, vectors, mem, canonical, effects, access, calls, stackEvents⟩ :=
      measure_call_short nested different short
    exact ⟨final, trace, path, by omega, live, pc, sp, regs, vectors, mem.symm ▸ nested.loaded,
      fun a _ => congrArg (·.cells a) mem, fun a n h => mem.symm ▸ h,
      by simpa only [EncodeSizeMeasureResult, if_pos short] using status, canonical, effects, access, calls, stackEvents⟩
  · have cap := Nat.le_of_not_gt short
    by_cases over : wordLimit ≤ subtreeLength records bytes 0
    · obtain ⟨final, trace, path, count, live, pc, status, sp, regs, vectors, cells, read, canonical, effects, access, calls, stackEvents⟩ :=
        measure_call_overflow nested different cap over
      exact ⟨final, trace, path, count, live, pc, sp, regs, vectors, retainCode cells, cells, read,
        by simpa only [EncodeSizeMeasureResult, if_neg short, if_pos over] using status, canonical, effects, access, calls, stackEvents⟩
    · obtain ⟨final, trace, path, count, live, pc, status, sp, regs, vectors, root, cells, read, canonical, effects, access, calls, stackEvents⟩ :=
        measure_call_success nested different cap (Nat.lt_of_not_ge over)
      exact ⟨final, trace, path, count, live, pc, sp, regs, vectors, retainCode cells, cells, read,
        by simpa only [EncodeSizeMeasureResult, if_neg short, if_neg over] using And.intro status root, canonical, effects, access, calls, stackEvents⟩

end Rlp.ARM64
