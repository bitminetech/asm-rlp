import RlpProofs.ARM64.MeasureChildOverflow
import RlpProofs.ARM64.MeasureList
import RlpProofs.ARM64.MeasureBytes
import RlpProofs.ARM64.MeasureRecord
import RlpProofs.ARM64.MeasureReturn

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference

/-- An unrepresentable current record is detected by its actual carry check.
The machine returns status 7 before writing that record's scratch slot. -/
theorem measure_overflow_record {base items dataBase scratch : Addr} {state : Arm64.State}
    {itemsOffset index : Nat} {records : Array Record} {data : ByteArray}
    (wf : WellFormed records data) (inside : index < records.size)
    (pc : state.pc = base + 0x270) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset)
    (dataPtr : state.readReg64 .x5 = dataBase)
    (scratchPtr : state.readReg64 .x6 = scratch + 8)
    (cursor : state.readReg64 .x7 = BitVec.ofNat 64 (index + 1))
    (indexFits : index + 1 < wordLimit)
    (record : RecordAt (machineMemory state) items (itemsOffset + 32 * index) (recordAt records index))
    (readRecord : ∀ lane ∈ [0, 8, 16, 24],
      state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + lane)) 8 = true)
    (readByte : (recordAt records index).kind = .bytes → (recordAt records index).length = 1 →
      let addr := dataBase + BitVec.ofNat 64 (recordAt records index).offset
      state.mem.canRead addr 1 = true ∧
        (state.mem.read8 addr).toNat = data[(recordAt records index).offset]!.toNat)
    (children : (recordAt records index).kind = .list → ChildInputs items scratch itemsOffset (index + 1)
      (index + (recordAt records index).items) records data state)
    (stopFits : (recordAt records index).kind = .list → index + (recordAt records index).items < 2 ^ 64)
    (overflow : wordLimit ≤ subtreeLength records data index) :
    ∃ final, Arm64.Steps (program base) state final ∧ final.status = .Running ∧
      final.pc = state.readReg64 .x30 ∧ final.readReg64 .x0 = 7#64 ∧
      final.mem = state.mem ∧ final.sp = state.sp := by
  have read0 : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index)) 8 = true := by
    simpa using readRecord 0 (by decide)
  obtain ⟨dispatched, head, mem, sp, live, next, x3, x5, x6, x7, x8, x10, x30, _⟩ :=
    measure_record_dispatch pc loaded running table cursor indexFits record read0 (readRecord 8 (by decide))
  have detected :
      ∃ atExit, Arm64.Steps (program base) dispatched atExit ∧ atExit.mem = dispatched.mem ∧
        atExit.sp = dispatched.sp ∧ atExit.status = .Running ∧ atExit.pc = base + 0x340 ∧
        KeepsRegs measureRegs dispatched atExit := by
    cases kind : (recordAt records index).kind with
    | bytes =>
      rw [if_pos kind] at next
      have payload (one : (recordAt records index).length = 1) :
          dispatched.mem.canRead (dispatched.readReg64 .x5 + dispatched.readReg64 .x10) 1 = true ∧
            (dispatched.mem.read8 (dispatched.readReg64 .x5 + dispatched.readReg64 .x10)).toNat =
              data[(recordAt records index).offset]!.toNat := by
        rw [mem, x5, dataPtr, x10]
        exact readByte kind one
      obtain ⟨atExit, middle, same, still, stack, kept, _, branch⟩ :=
        measure_bytes_length next (mem.symm ▸ loaded) live x8
          (by simpa [machineMemory, mem] using record.2.2.1)
          (mem.symm ▸ readRecord 16 (by decide)) payload
      have length := leaf_subtree_length (data := data) inside kind
      rw [← length, if_pos overflow] at branch
      exact ⟨atExit, middle, same, stack, still, branch, kept⟩
    | list =>
      rw [if_neg (by simp [kind])] at next
      have count : WordAt (machineMemory dispatched) items (itemsOffset + 32 * index + 24)
          (recordAt records index).items := by simpa [machineMemory, mem] using record.2.2.2
      have childInput : ChildInputs items scratch itemsOffset (index + 1)
          (index + (recordAt records index).items) records data dispatched := by
        intro i lower upper
        simpa [machineMemory, mem] using children kind i lower upper
      by_cases sumOverflow : wordLimit ≤
          childSum records data (index + 1) (index + (recordAt records index).items)
      · have partition := (wf.record index inside).2.2
        rw [kind] at partition
        obtain ⟨prepared, moves, memory, stack, ready, kept⟩ :=
          measure_list_setup next (mem.symm ▸ loaded) live (x3.trans table) (x6.trans scratchPtr) x7 x8 count
            (mem.symm ▸ readRecord 24 (by decide))
        have reads : ChildInputs items scratch itemsOffset (index + 1)
            (index + (recordAt records index).items) records data prepared := by
          intro i lower upper
          simpa [machineMemory, memory] using childInput i lower upper
        obtain ⟨atExit, tail, same, stack', live', pc', kept'⟩ :=
          measure_child_sum_overflow partition (stopFits kind) ready reads (by decide) (by simpa using sumOverflow)
        exact ⟨atExit, steps_then moves tail, same.trans memory, stack'.trans stack, live', pc',
          kept.trans kept'⟩
      · obtain ⟨atExit, middle, same, still, stack, kept, _, branch⟩ :=
          measure_list_length wf inside kind next (mem.symm ▸ loaded) live (x3.trans table)
            (x6.trans scratchPtr) x7 x8 count (mem.symm ▸ readRecord 24 (by decide)) childInput
            (stopFits kind) (Nat.lt_of_not_ge sumOverflow)
        rw [if_pos overflow] at branch
        exact ⟨atExit, middle, same, stack, still, branch, kept⟩
  obtain ⟨atExit, middle, same, stack, active, atExitPC, kept⟩ := detected
  obtain ⟨final, tail, live', ret, code, memory, stack', _⟩ :=
    MeasureExit.overflow.returns atExitPC ((same.trans mem).symm ▸ loaded) active
  exact ⟨final, steps_then head (steps_then middle tail), live', ret.trans ((kept 30 (by decide)).trans x30),
    code, memory.trans (same.trans mem), stack'.trans (stack.trans sp)⟩

end Rlp.ARM64
