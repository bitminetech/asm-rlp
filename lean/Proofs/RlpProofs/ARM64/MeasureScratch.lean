import RlpProofs.Word
import RlpProofs.ARM64.MeasureTraceStore
import RlpProofs.ChildSum
import Proofs.ARM64.ImportedPaddingSuffix
import Proofs.ARM64.ImportedCallerEntry

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

/-- The suffix already visited by the reverse measurement loop. -/
def ScratchSuffix (memory : Arm64.Memory) (scratch : Region)
    (records : Array Record) (data : ByteArray) (next : Nat) : Prop :=
  ∀ i, next ≤ i → i < records.size →
    WordAt memory.read8 scratch.base (8 + 8 * i) (subtreeLength records data i)

private theorem addr_nat (base : BitVec 64) (off : Nat) (fits : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  exact Nat.mod_eq_of_lt fits

/-- Storing the current record length extends the verified suffix by one entry.
Disjoint slots retain their previous bytes. -/
theorem scratch_suffix_store {memory : Arm64.Memory} {scratch : Region}
    {records : Array Record} {data : ByteArray} {index : Nat}
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (_indexInRange : index < records.size) (valueFits : subtreeLength records data index < wordLimit)
    (previous : ScratchSuffix memory scratch records data (index + 1)) :
    ScratchSuffix (memory.write64 (scratch.base + BitVec.ofNat 64 (8 + 8 * index))
      (BitVec.ofNat 64 (subtreeLength records data index))) scratch records data index := by
  intro other lower upper
  by_cases same : other = index
  · subst other
    exact Rlp.Layout.write_word_at memory scratch.base (8 + 8 * index) (subtreeLength records data index) valueFits
  · have old := previous other (by omega) upper
    refine ⟨old.1, fun lane => ?_⟩
    rw [read8_write64_outside_ne]
    · exact old.2 lane
    · intro writer equal
      unfold Region.Valid at valid
      unfold scratchSize at capacity
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
      have earlier : scratch.base.toNat + (8 + 8 * index + writer.val) < 2 ^ 64 := by
        have := writer.isLt
        omega
      have later : scratch.base.toNat + (8 + 8 * other + lane.val) < 2 ^ 64 := by
        have := lane.isLt
        omega
      have equalNat := congrArg BitVec.toNat equal
      rw [addr_nat _ _ later, addr_nat _ _ earlier] at equalNat
      have := writer.isLt
      omega

/-- A length store does not change bytes outside the declared scratch region. -/
theorem scratch_store_outside {memory : Arm64.Memory} {scratch : Region} {addr : BitVec 64}
    (index : Nat) (value : BitVec 64) (valid : scratch.Valid)
    (within : 8 + 8 * index + 8 ≤ scratch.bytes) (outside : ¬scratch.Contains addr) :
    (memory.write64 (scratch.base + BitVec.ofNat 64 (8 + 8 * index)) value).read8 addr =
      memory.read8 addr := by
  apply read8_write64_outside_ne
  intro lane equal
  rw [equal, BitVec.add_assoc, ← BitVec.ofNat_add] at outside
  exact outside (caller_region_contains_offset scratch valid (8 + 8 * index + lane.val) (by have := lane.isLt; omega))

theorem scratch_store_header {memory : Arm64.Memory} {scratch : Region}
    (index : Nat) (value : BitVec 64) (valid : scratch.Valid)
    (within : 8 + 8 * index + 8 ≤ scratch.bytes) (lane : Fin 8) :
    (memory.write64 (scratch.base + BitVec.ofNat 64 (8 + 8 * index)) value).read8
      (scratch.base + BitVec.ofNat 64 lane.val) =
      memory.read8 (scratch.base + BitVec.ofNat 64 lane.val) := by
  apply read8_write64_outside_ne
  intro writer equal
  unfold Region.Valid at valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  have header : scratch.base.toNat + lane.val < 2 ^ 64 := by have := lane.isLt; omega
  have slot : scratch.base.toNat + (8 + 8 * index + writer.val) < 2 ^ 64 := by
    have := writer.isLt
    omega
  have impossible := congrArg BitVec.toNat equal
  rw [addr_nat _ _ header, addr_nat _ _ slot] at impossible
  have := lane.isLt
  omega

/-- The concrete store and backward branch extend the measured suffix and
preserve the code image and every byte outside scratch. -/
theorem measure_store_suffix {base : Addr} {state : Arm64.State} {scratch : Region}
    {records : Array Record} {data : ByteArray} {index : Nat}
    (pc : state.pc = base + 0x328) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x6 = scratch.base + 8)
    (position : state.readReg64 .x7 = BitVec.ofNat 64 index)
    (length : state.readReg64 .x13 = BitVec.ofNat 64 (subtreeLength records data index))
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (inside : index < records.size) (fits : subtreeLength records data index < wordLimit)
    (previous : ScratchSuffix state.mem scratch records data (index + 1))
    (canWrite : state.mem.canWrite (scratch.base + BitVec.ofNat 64 (8 + 8 * index)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.pc = base + 0x270 ∧
      after.status = .Running ∧ after.sp = state.sp ∧ after.regs = state.regs ∧
      (program base).CodeLoaded after.mem ∧ ScratchSuffix after.mem scratch records data index ∧
      (∀ addr, ¬scratch.Contains addr → after.mem.read8 addr = state.mem.read8 addr) ∧
      after.mem = state.mem.write64 (scratch.base + BitVec.ofNat 64 (8 + 8 * index))
        (BitVec.ofNat 64 (subtreeLength records data index)) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ lane, lane < 8 → P (scratch.base + BitVec.ofNat 64 (8 + 8 * index + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 2 ∧
          trace.flatMap (·.writes) = (List.range 8).map
            (fun lane => scratch.base + BitVec.ofNat 64 (8 + 8 * index + lane)) ∧
          (∀ event ∈ trace, event.reads = []) ∧
          trace = measureStoreEvents base state.sp scratch.base index) := by
  obtain ⟨after, steps, next, still, stack, regs, memory, _, expected⟩ :=
    measure_store pc loaded running table position length fits canWrite
  refine ⟨after, steps, next, still, stack, regs, ?_, ?_, ?_, memory, ?_⟩
  · rw [memory]
    exact codeLoaded_writeSized loaded .X64 _ _ canWrite
  · rw [memory]
    exact scratch_suffix_store valid capacity inside fits previous
  · intro addr outside
    rw [memory]
    exact scratch_store_outside index _ valid (by unfold scratchSize at capacity; omega) outside

  · intro P ret code grant
    obtain ⟨checked, trace, path, count, _, _, _, _, _, _, _, access, writes, endpoint, observes⟩ :=
      measure_store_trace (ret := ret) pc loaded running code table position length fits canWrite grant
    rw [endpoint, ← expected] at path
    exact ⟨trace, path, count, writes, (fun e h => (access e h).1), observes⟩

end Rlp.ARM64
