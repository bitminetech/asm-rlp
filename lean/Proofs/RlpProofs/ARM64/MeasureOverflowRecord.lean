import RlpProofs.ARM64.MeasureChildOverflow
import RlpProofs.ARM64.MeasureList
import RlpProofs.ARM64.MeasureBytes
import RlpProofs.ARM64.MeasureRecord
import RlpProofs.ARM64.MeasureTraceReturn
import RlpProofs.ARM64.MeasureIteration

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
      final.mem = state.mem ∧ final.sp = state.sp ∧
      (∀ {P : Addr → Prop}, CodeProtected P base →
        (∀ i, i < records.size → ∀ lane, lane < 32 → P (items + BitVec.ofNat 64 (itemsOffset + 32 * i + lane))) →
        (∀ i, i < records.size → ∀ lane, lane < 8 → P (scratch + BitVec.ofNat 64 (8 + 8 * i + lane))) →
        ((recordAt records index).kind = .bytes → (recordAt records index).length = 1 →
          P (dataBase + BitVec.ofNat 64 (recordAt records index).offset)) →
        ∃ trace, ProtectedPath P base (state.readReg64 .x30) state trace final ∧
          trace.length ≤ 24 + 9 * (childrenOf records index).length ∧
          (∀ e ∈ trace, e.writes = []) ∧
          ReadsFrom trace (measureIterationReadable items dataBase scratch itemsOffset records index) ∧
          trace = measureRecordEvents base state.sp items dataBase scratch itemsOffset index records data ++
            [measureSiteEvent base state.sp 0x340, measureSiteEvent base state.sp 0x344]) := by
  have read0 : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index)) 8 = true := by
    simpa using readRecord 0 (by decide)
  obtain ⟨dispatched, head, mem, sp, live, next, x3, x5, x6, x7, x8, x10, x30, headProof⟩ :=
    measure_record_dispatch pc loaded running table cursor indexFits record read0 (readRecord 8 (by decide))
  have detected :
      ∃ atExit, Arm64.Steps (program base) dispatched atExit ∧ atExit.mem = dispatched.mem ∧
        atExit.sp = dispatched.sp ∧ atExit.status = .Running ∧ atExit.pc = base + 0x340 ∧
        KeepsRegs measureRegs dispatched atExit ∧
        (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
          (∀ i, i < records.size → ∀ lane, lane < 32 → P (items + BitVec.ofNat 64 (itemsOffset + 32 * i + lane))) →
          (∀ i, i < records.size → ∀ lane, lane < 8 → P (scratch + BitVec.ofNat 64 (8 + 8 * i + lane))) →
          ((recordAt records index).kind = .bytes → (recordAt records index).length = 1 →
            P (dataBase + BitVec.ofNat 64 (recordAt records index).offset)) →
          ∃ trace, ProtectedPrefix P base ret dispatched trace atExit ∧
            trace.length ≤ 16 + 9 * (childrenOf records index).length ∧
            (∀ e ∈ trace, e.writes = []) ∧
            ReadsFrom trace (measureIterationReadable items dataBase scratch itemsOffset records index) ∧
            trace = (match (recordAt records index).kind with
              | .bytes => measureByteLengthEvents base state.sp
                  (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16))
                  (dataBase + BitVec.ofNat 64 (recordAt records index).offset)
                  (recordAt records index).length (decide (data[(recordAt records index).offset]! < 0x80))
              | .list => measureListLengthEvents base state.sp items scratch itemsOffset index records data)) := by
    cases kind : (recordAt records index).kind with
    | bytes =>
      rw [if_pos kind] at next
      have payload (one : (recordAt records index).length = 1) :
          dispatched.mem.canRead (dispatched.readReg64 .x5 + dispatched.readReg64 .x10) 1 = true ∧
            (dispatched.mem.read8 (dispatched.readReg64 .x5 + dispatched.readReg64 .x10)).toNat =
              data[(recordAt records index).offset]!.toNat := by
        rw [mem, x5, dataPtr, x10]
        exact readByte kind one
      obtain ⟨atExit, middle, same, still, stack, kept, _, branch, bytePath⟩ :=
        measure_bytes_length next (mem.symm ▸ loaded) live x8
          (by simpa [machineMemory, mem] using record.2.2.1)
          (mem.symm ▸ readRecord 16 (by decide)) payload
      have length := leaf_subtree_length (data := data) inside kind
      rw [← length, if_pos overflow] at branch
      refine ⟨atExit, middle, same, stack, still, branch, kept, ?_⟩
      intro P ret code recordGrant _ byteGrant
      obtain ⟨trace, path, count, writes, reads, actual⟩ := bytePath (ret := ret) code
        (fun lane bound => by rw [Nat.add_assoc]; exact recordGrant index inside (16 + lane) (by omega))
        (fun one => by rw [x5, dataPtr, x10]; exact byteGrant rfl one)
      refine ⟨trace, path, by omega, writes, reads.mono ?_, ?_⟩
      · intro a access
        rcases access with word | ⟨one, ptr⟩
        · obtain ⟨lane, width, value⟩ := measure_range_member word
          exact Or.inl ⟨index, inside, 16 + lane, by omega, by simpa [Nat.add_assoc] using value⟩
        · rw [x5, dataPtr, x10] at ptr
          exact Or.inr (Or.inl ⟨index, inside, kind, one, ptr⟩)
      · rw [actual, sp, x5, dataPtr, x10]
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
        obtain ⟨prepared, moves, memory, stack, ready, kept, listSetup⟩ :=
          measure_list_setup next (mem.symm ▸ loaded) live (x3.trans table) (x6.trans scratchPtr) x7 x8 count
            (mem.symm ▸ readRecord 24 (by decide))
        have reads : ChildInputs items scratch itemsOffset (index + 1)
            (index + (recordAt records index).items) records data prepared := by
          intro i lower upper
          simpa [machineMemory, memory] using childInput i lower upper
        obtain ⟨atExit, tail, same, stack', live', pc', kept', childProof⟩ :=
          measure_child_sum_overflow partition (stopFits kind) ready reads (by decide) (by simpa using sumOverflow)
        refine ⟨atExit, steps_then moves tail, same.trans memory, stack'.trans stack, live', pc',
          kept.trans kept', ?_⟩
        intro P ret code recordGrant scratchGrant _
        have bound := (wf.record index inside).2.1
        obtain ⟨setup, setupPath, setupCount, setupWrites, setupReads, setupEvents⟩ := listSetup (ret := ret) code
          (fun lane fits => by rw [Nat.add_assoc]; exact recordGrant index inside (24 + lane) (by omega))
        obtain ⟨childTrace, childPath, childCount, childWrites, childReads, childEvents⟩ := childProof (ret := ret) code
          (fun i _ hi lane fits => by rw [Nat.add_assoc]; exact recordGrant i (by omega) (24 + lane) (by omega))
          (fun i _ hi lane fits => scratchGrant i (by omega) lane fits)
        refine ⟨setup ++ childTrace, setupPath.append childPath, ?_,
          (fun e h => (List.mem_append.mp h).elim (setupWrites e) (childWrites e)), ?_, ?_⟩
        · simp only [List.length_append, setupCount, childrenOf]
          omega
        · refine ReadsFrom.append (ReadsFrom.mono setupReads ?_) (ReadsFrom.mono childReads ?_)
          · intro a read
            obtain ⟨lane, width, value⟩ := measure_range_member read
            exact Or.inl ⟨index, inside, 24 + lane, by omega, by simpa [Nat.add_assoc] using value⟩
          · intro a read
            obtain ⟨i, hi, kinds⟩ := read
            rcases kinds with ⟨_, recordRead⟩ | ⟨lo, slotRead⟩
            · obtain ⟨lane, width, value⟩ := measure_range_member recordRead
              exact Or.inl ⟨i, by omega, 24 + lane, by omega, by simpa [Nat.add_assoc] using value⟩
            · obtain ⟨lane, width, value⟩ := measure_range_member slotRead
              exact Or.inr (Or.inr ⟨i, lo, by omega, lane, width, value⟩)
        · rw [setupEvents, childEvents, stack, sp, measureListLengthEvents, if_neg (Nat.not_lt_of_ge sumOverflow),
            List.append_nil]
          rfl
      · obtain ⟨atExit, middle, same, still, stack, kept, _, branch, listProof⟩ :=
          measure_list_length wf inside kind next (mem.symm ▸ loaded) live (x3.trans table)
            (x6.trans scratchPtr) x7 x8 count (mem.symm ▸ readRecord 24 (by decide)) childInput
            (stopFits kind) (Nat.lt_of_not_ge sumOverflow)
        rw [if_pos overflow] at branch
        refine ⟨atExit, middle, same, stack, still, branch, kept, ?_⟩
        intro P ret code recordGrant scratchGrant _
        have bound := (wf.record index inside).2.1
        obtain ⟨trace, path, length, writes, reads, actual⟩ := listProof (ret := ret) code
          (fun i _ hi lane fits => by rw [Nat.add_assoc]; exact recordGrant i (by omega) (24 + lane) (by omega))
          (fun i _ hi lane fits => scratchGrant i (by omega) lane fits)
        refine ⟨trace, path, by omega, writes, reads.mono ?_, ?_⟩
        · intro a read
          obtain ⟨i, hi, kinds⟩ := read
          rcases kinds with ⟨_, recordRead⟩ | ⟨lo, slotRead⟩
          · obtain ⟨lane, width, value⟩ := measure_range_member recordRead
            exact Or.inl ⟨i, by omega, 24 + lane, by omega, by simpa [Nat.add_assoc] using value⟩
          · obtain ⟨lane, width, value⟩ := measure_range_member slotRead
            exact Or.inr (Or.inr ⟨i, lo, by omega, lane, width, value⟩)
        · rw [actual, sp]
  obtain ⟨atExit, middle, same, stack, active, atExitPC, kept, middleProof⟩ := detected
  have link : atExit.readReg64 .x30 = state.readReg64 .x30 := (kept 30 (by decide)).trans x30
  have mapped : (program base).CodeLoaded atExit.mem := (same.trans mem).symm ▸ loaded
  obtain ⟨final, tail, live', ret, status, memory, stack', _, endpoint⟩ :=
    MeasureExit.overflow.returns atExitPC mapped active
  refine ⟨final, steps_then head (steps_then middle tail), live', ret.trans link,
    status, memory.trans (same.trans mem), stack'.trans (stack.trans sp), ?_⟩
  intro P code recordGrant scratchGrant byteGrant
  obtain ⟨first, initialPath, firstCount, headWrites, headReads, headActual⟩ := headProof (ret := state.readReg64 .x30) code
    (fun lane fits => recordGrant index inside lane (by omega))
  obtain ⟨second, lengthPath, lengthCount, lengthWrites, lengthReads, lengthActual⟩ := middleProof (ret := state.readReg64 .x30) code
    recordGrant scratchGrant byteGrant
  obtain ⟨out, last, exit⟩ := measure_return_trace .overflow atExitPC mapped active code
  have tailPath := exit.path
  rw [exit.endpoint, ← endpoint, link] at tailPath
  refine ⟨(first ++ second) ++ last, (initialPath.append lengthPath).close tailPath, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, firstCount, exit.steps]
    omega
  · intro e h
    rcases List.mem_append.mp h with earlier | later
    · exact (List.mem_append.mp earlier).elim (headWrites e) (lengthWrites e)
    · exact exit.writes e later
  · have head : ReadsFrom first (measureIterationReadable items dataBase scratch itemsOffset records index) := by
      intro e belongs a read
      obtain ⟨lane, fits, value⟩ := headReads e belongs a read
      exact Or.inl ⟨index, inside, lane, by omega, value⟩
    exact (head.append lengthReads).append (.no_reads exit.reads)
  · rw [headActual, lengthActual, exit.observations, stack, sp]
    rfl

end Rlp.ARM64
