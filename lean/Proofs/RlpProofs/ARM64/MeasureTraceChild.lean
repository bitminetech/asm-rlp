import RlpProofs.ARM64.MeasureChild
import RlpProofs.ARM64.MeasureTraceStore

namespace Rlp.ARM64

open Rlp.Layout Crypto.ARM64.Imported
open Rlp.Baseline (Event)

/-- Addresses in one little-endian scratch slot. The store and indexed child
load use exactly this list. -/
def measureSlotBytes (scratch : Addr) (index : Nat) : List Addr :=
  (List.range 8).map fun lane => scratch + BitVec.ofNat 64 (8 + 8 * index + lane)

set_option maxRecDepth 16384 in
/-- A child's length load may read only the eight bytes supplied by the
earlier scratch store, and the recorded event identifies those exact bytes. -/
theorem measure_child_load_trace {P : Addr → Prop} {base ret scratch : Addr} {state : Arm64.State}
    {cursor value : Nat}
    (pc : state.pc = base + 0x2e8) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (table : state.readReg64 .x6 = scratch + 8) (position : state.readReg64 .x12 = BitVec.ofNat 64 cursor)
    (word : WordAt (machineMemory state) scratch (8 + 8 * cursor) value)
    (readable : state.mem.canRead (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) 8 = true)
    (grant : ∀ addr ∈ measureSlotBytes scratch cursor, P addr) :
    let after := (state.writeReg64 .x14 (BitVec.ofNat 64 value)).advancePC
    ∃ event, ProtectedPrefix P base ret state [event] after ∧ after.pc = base + 0x2ec ∧
      event.reads = measureSlotBytes scratch cursor ∧ event.writes = [] ∧ event.sp = state.sp ∧
      [event] = measureChildLoadEvents base state.sp (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) := by
  let inst : Arm64.Instr := .ldr .W64 .X64 false .x14 (.RegOffset .x6 .x12 .UXTX 3)
  have decoded : imageInstruction 0x2e8 = some inst := by decide +kernel
  obtain ⟨step, next⟩ := measure_child_load pc loaded running table position word readable
  have address : state.readReg64 .x6 + (state.readReg64 .x12 <<< 3) =
      scratch + BitVec.ofNat 64 (8 + 8 * cursor) := by
    rw [table, position, BitVec.shiftLeft_eq_mul_twoPow]
    change scratch + BitVec.ofNat 64 8 + (BitVec.ofNat 64 cursor * BitVec.ofNat 64 8) = _
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm cursor]
  have protects : ProtectedAccesses P inst state := by
    simp [ProtectedAccesses, inst, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.MemWidth.bytes, address]
    intro i hi
    apply grant
    apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr hi, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  have checked := ProtectedRetirement.of_step (by decide) decoded pc loaded running
    (by exact running) step (by rfl) (fetch_protected code (by decide) pc) protects
  refine ⟨observation inst state, .next checked rfl (.empty _), next, ?_, rfl, rfl, ?_⟩
  · simp [observation, inst, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      address, measureSlotBytes]
    change (List.range 8).map (fun lane => (scratch + BitVec.ofNat 64 (8 + 8 * cursor)) +
      BitVec.ofNat 64 lane) = _
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  · change [measureEvent state.pc state.sp (measureByteRange (state.readReg64 .x6 +
        (state.readReg64 .x12 <<< 3)) 8)] = _
    rw [pc, address]
    rfl


theorem measure_child_read_initialized {scratch : Addr} {index : Nat} {read : Event}
    {earlier : List Event} (reader : read.reads = measureSlotBytes scratch index)
    (stored : earlier.flatMap (·.writes) = measureSlotBytes scratch index) :
    ∀ addr ∈ read.reads, addr ∈ earlier.flatMap (·.writes) := by
  rw [reader, stored]
  exact fun _ h => h

/-- Every byte of the measured suffix has a concrete earlier store event.
This invariant is separate from the numerical scratch-layout invariant. -/
def InitializedSlots (scratch : Addr) (next count : Nat) (previous : List Event) : Prop :=
  ∀ i, next ≤ i → i < count →
    ∀ addr ∈ measureSlotBytes scratch i, addr ∈ previous.flatMap (·.writes)

theorem initialized_slots_empty (scratch : Addr) (count : Nat) :
    InitializedSlots scratch count count [] :=
  fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim

theorem initialized_slots_store {scratch : Addr} {index count : Nat}
    {previous writes : List Event}
    (old : InitializedSlots scratch (index + 1) count previous)
    (stored : writes.flatMap (·.writes) = measureSlotBytes scratch index) :
    InitializedSlots scratch index count (previous ++ writes) := by
  intro i lower upper addr byte
  rw [List.flatMap_append, List.mem_append, stored]
  by_cases eq : i = index
  · exact Or.inr (eq ▸ byte)
  · exact Or.inl (old i (by omega) upper addr byte)

theorem initialized_slots_child_read {scratch : Addr} {index cursor count : Nat} {event : Event}
    {previous : List Event} (initialized : InitializedSlots scratch index count previous)
    (lower : index ≤ cursor) (upper : cursor < count)
    (reads : event.reads = measureSlotBytes scratch cursor) :
    ∀ addr ∈ event.reads, addr ∈ previous.flatMap (·.writes) := by
  rw [reads]
  exact initialized cursor lower upper

end Rlp.ARM64
