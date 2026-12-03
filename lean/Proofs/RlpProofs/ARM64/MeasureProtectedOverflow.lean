import RlpProofs.ARM64.MeasureLoop
import RlpProofs.ARM64.MeasureOverflowRecord
import RlpProofs.WorkBound
import RlpProofs.ARM64.MeasureWrittenRange

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Crypto.Baseline (Region)

/-- The reverse loop stores representable suffix records until its first
unrepresentable record, then returns the overflow code. -/
theorem measure_loop_protected_overflow {P : Addr → Prop} {base items dataBase link : Addr} {scratch : Region}
    {start : Nat} {records : Array Record} {data : ByteArray} {state : Arm64.State}
    (wf : WellFormed records data) (countFits : records.size < wordLimit)
    (rootOverflow : wordLimit ≤ subtreeLength records data 0)
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (recordOutside : ∀ i, i < records.size → ∀ lane, lane < 32 →
      ¬scratch.Contains (recordAddr items start i lane))
    (leafOutside : ∀ i, i < records.size → (recordAt records i).kind = .bytes →
      (recordAt records i).length = 1 → ¬scratch.Contains (leafAddr dataBase records i))
    (input : MeasureLoopMemory items dataBase scratch start records data state.mem)
    (pc : state.pc = base + 0x270) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (codeProtected : CodeProtected P base)
    (grants : MeasureIterationGrants P items dataBase scratch start records)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 start)
    (dataPtr : state.readReg64 .x5 = dataBase) (scratchPtr : state.readReg64 .x6 = scratch.base + 8)
    (cursor : state.readReg64 .x7 = BitVec.ofNat 64 records.size)
    (savedLink : state.readReg64 .x30 = link) :
    ∃ final trace, ProtectedPath P base link state trace final ∧
      trace.length ≤ 3 + 24 * records.size + 9 * childIterations records records.size ∧ final.status = .Running ∧
      final.pc = link ∧ final.readReg64 .x0 = 7#64 ∧ final.sp = state.sp ∧
      (∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      AccessTrace (measureInputByte items dataBase start records) (measureSuffixByte scratch.base records 0)
        [] trace ∧
      (∃ first, ScratchSuffix final.mem scratch records data first ∧
        WritesTo trace (measureSuffixByte scratch.base records first)) ∧
      (∀ addr, addr ∈ trace.flatMap (·.writes) ↔
        writtenSlotRange scratch.base (measureStoreCutoff records data records.size) records.size addr) ∧
      trace = measureLoopEvents base state.sp items dataBase scratch.base start records data records.size := by
  let Inv (n : Nat) (s : Arm64.State) : Prop :=
    n ≤ records.size ∧ s.pc = base + 0x270 ∧ (program base).CodeLoaded s.mem ∧
    s.status = .Running ∧ s.readReg64 .x7 = BitVec.ofNat 64 n ∧
    s.readReg64 .x3 = items + BitVec.ofNat 64 start ∧ s.readReg64 .x5 = dataBase ∧
    s.readReg64 .x6 = scratch.base + 8 ∧ s.readReg64 .x30 = link ∧ s.sp = state.sp ∧
    MeasureLoopMemory items dataBase scratch start records data s.mem ∧
    ScratchSuffix s.mem scratch records data n ∧
    (∀ addr, ¬scratch.Contains addr → s.mem.read8 addr = state.mem.read8 addr)
  have go (n : Nat) (s : Arm64.State) (ready : Inv n s) (prior : List Addr)
      (initialized : ∀ a, measureSuffixByte scratch.base records n a → a ∈ prior) :
      ∃ final trace, ProtectedPath P base link s trace final ∧
        trace.length ≤ 3 + 24 * n + 9 * childIterations records n ∧ final.status = .Running ∧
        final.pc = link ∧ final.readReg64 .x0 = 7#64 ∧ final.sp = state.sp ∧
        (∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
        AccessTrace (measureInputByte items dataBase start records) (measureSuffixByte scratch.base records 0)
          prior trace ∧
        (∃ first, first ≤ n ∧ ScratchSuffix final.mem scratch records data first ∧
          WritesTo trace (measureSuffixByte scratch.base records first)) ∧
        (∀ addr, addr ∈ trace.flatMap (·.writes) ↔
          writtenSlotRange scratch.base (measureStoreCutoff records data n) n addr) ∧
        trace = measureLoopEvents base s.sp items dataBase scratch.base start records data n := by
    induction n generalizing s prior with
    | zero =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, suffix, _⟩ := ready
      exact (Nat.not_le_of_lt (suffix 0 (Nat.le_refl _) wf.nonempty).1 rootOverflow).elim
    | succ n ih =>
      obtain ⟨bound, here, code, live, atCursor, atTable, atData, atScratch, atLink,
        atSP, layout, suffix, frame⟩ := ready
      have inside : n < records.size := by omega
      have endBound : n + (recordAt records n).items ≤ records.size := (wf.record n inside).2.1
      have children (_ : (recordAt records n).kind = .list) :
          ChildInputs items scratch.base start (n + 1) (n + (recordAt records n).items) records data s := by
        intro i lower upper
        have inBounds : i < records.size := Nat.lt_of_lt_of_le upper endBound
        exact ⟨(layout.record i inBounds).2.2.2, suffix i lower inBounds,
          layout.readRecord i inBounds 24 (by decide), layout.readSlot i inBounds⟩
      by_cases overflow : wordLimit ≤ subtreeLength records data n
      · obtain ⟨final, _, status, ret, result, memory, stack, proof⟩ :=
          measure_overflow_record wf inside here code live atTable atData atScratch atCursor
            (Nat.lt_of_le_of_lt bound countFits) (layout.record n inside) (layout.readRecord n inside)
            (layout.readLeaf n inside) children (fun _ => Nat.lt_of_le_of_lt endBound countFits) overflow
        obtain ⟨trace, path, count, writes, reads, actual⟩ := proof codeProtected grants.record grants.scratch (grants.payload n inside)
        refine ⟨final, trace, atLink ▸ path, ?_, status, ret.trans atLink, result, stack.trans atSP,
          (fun addr outside => by rw [memory]; exact frame addr outside), ?_, ?_, ?_, ?_⟩
        · rw [childIterations]
          omega
        · exact measure_iteration_accesses reads initialized
            (.of_flatMap (List.flatMap_eq_nil_iff.mpr writes) (by simp))
        · exact ⟨n + 1, Nat.le_refl _, memory.symm ▸ suffix,
            .of_flatMap (List.flatMap_eq_nil_iff.mpr writes) (by simp)⟩
        · rw [measureStoreCutoff, if_pos overflow]
          exact written_slots_empty (List.flatMap_eq_nil_iff.mpr writes)
        · rw [measureLoopEvents, if_neg (Nat.not_lt_of_ge overflow)]
          exact actual
      · obtain ⟨next, _, loopPC, still, stack, loadedNext, nextTable, nextData,
          nextScratch, nextCursor, nextLink, nextSuffix, unchanged, memory, proof⟩ :=
          measure_iteration wf inside here code live atTable atData atScratch atCursor
            (Nat.lt_of_le_of_lt bound countFits) (layout.record n inside) (layout.readRecord n inside)
            (layout.readLeaf n inside) children (fun _ => Nat.lt_of_le_of_lt endBound countFits)
            valid capacity (Nat.lt_of_not_ge overflow) suffix (layout.writeSlot n inside)
        have after : Inv n next := by
          refine ⟨by omega, loopPC, loadedNext, still, nextCursor, nextTable.trans atTable,
            nextData.trans atData, nextScratch.trans atScratch, nextLink.trans atLink, stack.trans atSP,
            ?_, nextSuffix, fun addr outside => (unchanged addr outside).trans (frame addr outside)⟩
          rw [memory]
          exact layout.update recordOutside leafOutside valid capacity n inside _
        obtain ⟨first, prefixPath, headCount, writes, reads, headActual⟩ := proof (ret := link) codeProtected grants
        obtain ⟨final, tail, body, tailCount, status, ret, result, stack', finalFrame, tailAccess, ⟨firstIndex, firstBound, finalSuffix, suffixWrites⟩, tailWritten, tailActual⟩ :=
          ih next after (first.flatMap (·.writes) ++ prior) (measure_initialize_suffix initialized writes)
        refine ⟨final, first ++ tail, prefixPath.close body, ?_, status, ret, result, stack', finalFrame, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, childIterations]
          omega
        · exact (measure_iteration_accesses reads initialized (measure_store_writes inside writes)).append tailAccess
        · have covers : WritesTo first (measureSuffixByte scratch.base records firstIndex) := by
            refine WritesTo.of_flatMap writes ?_
            intro addr member
            obtain ⟨lane, fits, rfl⟩ := List.mem_map.mp member
            exact ⟨n, firstBound, inside, lane, List.mem_range.mp fits, rfl⟩
          exact ⟨firstIndex, by omega, finalSuffix, writes_append covers suffixWrites⟩
        · rw [measureStoreCutoff, if_neg overflow]
          exact written_slots_add (cutoff_le n) writes tailWritten
        · rw [headActual, tailActual, stack, measureLoopEvents, if_pos (Nat.lt_of_not_ge overflow), List.append_assoc]
  have initial : Inv records.size state := ⟨Nat.le_refl _, pc, loaded, running, cursor, table, dataPtr, scratchPtr,
    savedLink, rfl, input, (fun i ge lt => (Nat.not_lt_of_ge ge lt).elim), fun _ _ => rfl⟩
  have initialized : ∀ a, measureSuffixByte scratch.base records records.size a → a ∈ ([] : List Addr) := by
    intro a h
    obtain ⟨i, lo, hi, _⟩ := h
    omega
  obtain ⟨final, trace, path, bound, live, ret, status, sp, memory, pathAccess, ⟨first, _, tail, writes⟩, exactRange, actual⟩ :=
    go records.size state initial [] initialized
  exact ⟨final, trace, path, bound, live, ret, status, sp, memory, pathAccess, ⟨first, tail, writes⟩, exactRange, actual⟩

end Rlp.ARM64
