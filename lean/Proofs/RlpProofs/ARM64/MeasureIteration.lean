import RlpProofs.ARM64.MeasureRecord
import RlpProofs.ARM64.MeasureBytes
import RlpProofs.ARM64.MeasureList
import RlpProofs.ARM64.MeasureScratch

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

structure MeasureIterationGrants (P : Addr → Prop) (items dataBase : Addr)
    (scratch : Region) (itemsOffset : Nat) (records : Array Record) : Prop where
  record : ∀ i, i < records.size → ∀ lane, lane < 32 →
    P (items + BitVec.ofNat 64 (itemsOffset + 32 * i + lane))
  scratch : ∀ i, i < records.size → ∀ lane, lane < 8 →
    P (scratch.base + BitVec.ofNat 64 (8 + 8 * i + lane))
  payload : ∀ i, i < records.size → (recordAt records i).kind = .bytes →
    (recordAt records i).length = 1 → P (dataBase + BitVec.ofNat 64 (recordAt records i).offset)

/-- Retire one representable record through the loop's actual dispatch, length
calculation, scratch store, and back edge. -/
theorem measure_iteration {base items dataBase : Addr} {scratch : Region} {state : Arm64.State}
    {itemsOffset index : Nat} {records : Array Record} {data : ByteArray}
    (wf : WellFormed records data) (inside : index < records.size)
    (pc : state.pc = base + 0x270) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset)
    (dataPtr : state.readReg64 .x5 = dataBase)
    (scratchPtr : state.readReg64 .x6 = scratch.base + 8)
    (cursor : state.readReg64 .x7 = BitVec.ofNat 64 (index + 1))
    (indexFits : index + 1 < wordLimit)
    (record : RecordAt (machineMemory state) items (itemsOffset + 32 * index) (recordAt records index))
    (readRecord : ∀ lane ∈ [0, 8, 16, 24],
      state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + lane)) 8 = true)
    (readByte : (recordAt records index).kind = .bytes → (recordAt records index).length = 1 →
      let addr := dataBase + BitVec.ofNat 64 (recordAt records index).offset
      state.mem.canRead addr 1 = true ∧
        (state.mem.read8 addr).toNat = data[(recordAt records index).offset]!.toNat)
    (children : (recordAt records index).kind = .list → ChildInputs items scratch.base itemsOffset (index + 1)
      (index + (recordAt records index).items) records data state)
    (stopFits : (recordAt records index).kind = .list → index + (recordAt records index).items < 2 ^ 64)
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (fits : subtreeLength records data index < wordLimit)
    (previous : ScratchSuffix state.mem scratch records data (index + 1))
    (canWrite : state.mem.canWrite (scratch.base + BitVec.ofNat 64 (8 + 8 * index)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.pc = base + 0x270 ∧
      after.status = .Running ∧ after.sp = state.sp ∧ (program base).CodeLoaded after.mem ∧
      after.readReg64 .x3 = state.readReg64 .x3 ∧ after.readReg64 .x5 = state.readReg64 .x5 ∧
      after.readReg64 .x6 = state.readReg64 .x6 ∧ after.readReg64 .x7 = BitVec.ofNat 64 index ∧
      after.readReg64 .x30 = state.readReg64 .x30 ∧ ScratchSuffix after.mem scratch records data index ∧
      (∀ addr, ¬scratch.Contains addr → after.mem.read8 addr = state.mem.read8 addr) ∧
      after.mem = state.mem.write64 (scratch.base + BitVec.ofNat 64 (8 + 8 * index))
        (BitVec.ofNat 64 (subtreeLength records data index)) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        MeasureIterationGrants P items dataBase scratch itemsOffset records →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧
          trace.length ≤ 24 + 9 * (childrenOf records index).length ∧
          trace.flatMap (·.writes) = (List.range 8).map
            (fun lane => scratch.base + BitVec.ofNat 64 (8 + 8 * index + lane))) := by
  have read0 : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index)) 8 = true := by
    simpa using readRecord 0 (by decide)
  obtain ⟨dispatched, head, mem, sp, live, next, x3, x5, x6, x7, x8, x10, x30, headTrace⟩ :=
    measure_record_dispatch pc loaded running table cursor indexFits record read0 (readRecord 8 (by decide))
  have computed :
      ∃ ready, Arm64.Steps (program base) dispatched ready ∧ ready.mem = dispatched.mem ∧
        ready.status = .Running ∧ ready.sp = dispatched.sp ∧ KeepsRegs measureRegs dispatched ready ∧
        ready.readReg64 .x13 = BitVec.ofNat 64 (subtreeLength records data index) ∧ ready.pc = base + 0x328 ∧
        (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
          MeasureIterationGrants P items dataBase scratch itemsOffset records →
          ∃ trace, ProtectedPrefix P base ret dispatched trace ready ∧
            trace.length ≤ 16 + 9 * (childrenOf records index).length ∧
            (∀ event ∈ trace, event.writes = [])) := by
    cases kind : (recordAt records index).kind with
    | bytes =>
      rw [if_pos kind] at next
      have payload (one : (recordAt records index).length = 1) :
          dispatched.mem.canRead (dispatched.readReg64 .x5 + dispatched.readReg64 .x10) 1 = true ∧
            (dispatched.mem.read8 (dispatched.readReg64 .x5 + dispatched.readReg64 .x10)).toNat =
              data[(recordAt records index).offset]!.toNat := by
        rw [mem, x5, dataPtr, x10]
        exact readByte kind one
      obtain ⟨ready, middle, same, still, stack, kept, length, targetPC, path⟩ :=
        measure_bytes_length next (mem.symm ▸ loaded) live x8
          (by simpa [machineMemory, mem] using record.2.2.1)
          (mem.symm ▸ readRecord 16 (by decide)) payload
      have eq := leaf_subtree_length (data := data) inside kind
      rw [← eq] at length targetPC
      rw [if_neg (Nat.not_le.mpr fits)] at targetPC
      refine ⟨ready, middle, same, still, stack, kept, length, targetPC, ?_⟩
      intro P ret code grant
      obtain ⟨trace, retired, count, noWrites⟩ := path (ret := ret) code
        (fun lane fits => by rw [Nat.add_assoc]; exact grant.record index inside (16 + lane) (by omega))
        (fun one => by rw [x5, dataPtr, x10]; exact grant.payload index inside kind one)
      exact ⟨trace, retired, by omega, noWrites⟩
    | list =>
      rw [if_neg (by simp [kind])] at next
      have payloadFits : childSum records data (index + 1) (index + (recordAt records index).items) <
          wordLimit := by
        have length := list_subtree_length (data := data) inside kind
        rw [length] at fits
        omega
      obtain ⟨ready, middle, same, still, stack, kept, length, targetPC, path⟩ :=
        measure_list_length wf inside kind next (mem.symm ▸ loaded) live (x3.trans table)
          (x6.trans scratchPtr) x7 x8 (by simpa [machineMemory, mem] using record.2.2.2)
          (mem.symm ▸ readRecord 24 (by decide))
          (by intro i h lower; simpa [machineMemory, mem] using children kind i h lower)
          (stopFits kind) payloadFits
      rw [if_neg (Nat.not_le.mpr fits)] at targetPC
      refine ⟨ready, middle, same, still, stack, kept, length, targetPC, ?_⟩
      intro P ret code grant
      have bound := (wf.record index inside).2.1
      obtain ⟨trace, retired, count, noWrites⟩ := path (ret := ret) code
        (fun i _ upper lane fits => by rw [Nat.add_assoc]; exact grant.record i (by omega) (24 + lane) (by omega))
        (fun i _ upper lane fits => grant.scratch i (by omega) lane fits)
      exact ⟨trace, retired, by omega, noWrites⟩
  obtain ⟨ready, middle, same, still, stack, kept, length, nextPC, middleTrace⟩ := computed
  have observed := same.trans mem
  obtain ⟨after, tail, back, active, finalSP, regs, code, suffix, outside, updated, tailTrace⟩ :=
    measure_store_suffix nextPC (observed.symm ▸ loaded) still
      ((kept 6 (by decide)).trans (x6.trans scratchPtr)) ((kept 7 (by decide)).trans x7)
      length valid capacity inside fits (observed.symm ▸ previous) (observed.symm ▸ canWrite)
  have inherited : KeepsRegs measureRegs ready after := KeepsRegs.of_regfile regs
  have preserved := kept.trans inherited
  refine ⟨after, steps_then head (steps_then middle tail), back, active, finalSP.trans (stack.trans sp),
    code, (preserved 3 (by decide)).trans x3, (preserved 5 (by decide)).trans x5,
    (preserved 6 (by decide)).trans x6, (preserved 7 (by decide)).trans x7,
    (preserved 30 (by decide)).trans x30, suffix, fun addr h => (outside addr h).trans
      (congrArg (·.read8 addr) observed), (by rw [updated, observed]), ?_⟩
  intro P ret protectedCode grant
  obtain ⟨first, headPath, headCount, headWrites, _⟩ :=
    headTrace (ret := ret) protectedCode (fun lane width => grant.record index inside lane (by omega))
  obtain ⟨second, middlePath, sumCount, sumWrites⟩ := middleTrace (ret := ret) protectedCode grant
  obtain ⟨third, tailPath, tailCount, tailWrites⟩ := tailTrace (ret := ret) protectedCode (grant.scratch index inside)
  have noHead : first.flatMap (·.writes) = [] := List.flatMap_eq_nil_iff.mpr headWrites
  have noMiddle : second.flatMap (·.writes) = [] := List.flatMap_eq_nil_iff.mpr sumWrites
  refine ⟨(first ++ second) ++ third, (headPath.append middlePath).append tailPath, ?_, ?_⟩
  · simp only [List.length_append, headCount, tailCount]
    omega
  · simp [List.flatMap_append, noHead, noMiddle, tailWrites]

end Rlp.ARM64
