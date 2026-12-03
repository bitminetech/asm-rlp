import RlpProofs.ARM64.MeasureLoop
import RlpProofs.ARM64.MeasureTraceDone
import RlpProofs.WorkBound
import RlpProofs.ARM64.MeasureWrittenRange

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference
open Crypto.Baseline (Region)

/-- Retire the complete representable reverse loop under protected-code
and data grants. The count is charged once per record and direct child. -/
theorem measure_loop_protected_success {P : Addr → Prop} {base items dataBase link : Addr}
    {scratch : Region} {start : Nat} {records : Array Record} {data : ByteArray} {state : Arm64.State}
    (wf : WellFormed records data) (countFits : records.size < wordLimit)
    (lengthsFit : ∀ i, i < records.size → subtreeLength records data i < wordLimit)
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (recordOutside : ∀ i, i < records.size → ∀ lane, lane < 32 →
      ¬scratch.Contains (recordAddr items start i lane))
    (leafOutside : ∀ i, i < records.size → (recordAt records i).kind = .bytes →
      (recordAt records i).length = 1 → ¬scratch.Contains (leafAddr dataBase records i))
    (input : MeasureLoopMemory items dataBase scratch start records data state.mem)
    (pc : state.pc = base + 0x270) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) (code : CodeProtected P base)
    (grants : MeasureIterationGrants P items dataBase scratch start records)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 start)
    (dataPtr : state.readReg64 .x5 = dataBase) (scratchPtr : state.readReg64 .x6 = scratch.base + 8)
    (cursor : state.readReg64 .x7 = BitVec.ofNat 64 records.size)
    (savedLink : state.readReg64 .x30 = link) :
    ∃ final trace, ProtectedPath P base link state trace final ∧
      trace.length ≤ 3 + 24 * records.size + 9 * childIterations records records.size ∧
      final.status = .Running ∧ final.pc = link ∧ final.readReg64 .x0 = 0#64 ∧
      final.sp = state.sp ∧ ScratchSuffix final.mem scratch records data 0 ∧
      (∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      (∀ k : Fin 8, final.mem.read8 (scratch.base + BitVec.ofNat 64 k.val) =
        state.mem.read8 (scratch.base + BitVec.ofNat 64 k.val)) ∧
      AccessTrace (measureInputByte items dataBase start records) (measureSuffixByte scratch.base records 0)
        [] trace ∧
      (∀ addr, addr ∈ trace.flatMap (·.writes) ↔ writtenSlotRange scratch.base 0 records.size addr) ∧
      trace = measureLoopEvents base state.sp items dataBase scratch.base start records data records.size := by
  let Inv (n : Nat) (s : Arm64.State) : Prop :=
    n ≤ records.size ∧ s.pc = base + 0x270 ∧ (program base).CodeLoaded s.mem ∧
    s.status = .Running ∧ s.readReg64 .x7 = BitVec.ofNat 64 n ∧
    s.readReg64 .x3 = items + BitVec.ofNat 64 start ∧ s.readReg64 .x5 = dataBase ∧
    s.readReg64 .x6 = scratch.base + 8 ∧ s.readReg64 .x30 = link ∧ s.sp = state.sp ∧
    MeasureLoopMemory items dataBase scratch start records data s.mem ∧
    ScratchSuffix s.mem scratch records data n ∧
    (∀ addr, ¬scratch.Contains addr → s.mem.read8 addr = state.mem.read8 addr) ∧
    (∀ k : Fin 8, s.mem.read8 (scratch.base + BitVec.ofNat 64 k.val) =
      state.mem.read8 (scratch.base + BitVec.ofNat 64 k.val))
  have go (n : Nat) (s : Arm64.State) (ready : Inv n s) (prior : List Addr)
      (initialized : ∀ a, measureSuffixByte scratch.base records n a → a ∈ prior) :
      ∃ final trace, ProtectedPath P base link s trace final ∧
        trace.length ≤ 3 + 24 * n + 9 * childIterations records n ∧
        final.status = .Running ∧ final.pc = link ∧ final.readReg64 .x0 = 0#64 ∧
        final.sp = state.sp ∧ ScratchSuffix final.mem scratch records data 0 ∧
        (∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
        (∀ k : Fin 8, final.mem.read8 (scratch.base + BitVec.ofNat 64 k.val) =
          state.mem.read8 (scratch.base + BitVec.ofNat 64 k.val)) ∧
        AccessTrace (measureInputByte items dataBase start records) (measureSuffixByte scratch.base records 0)
          prior trace ∧
        (∀ addr, addr ∈ trace.flatMap (·.writes) ↔ writtenSlotRange scratch.base 0 n addr) ∧
        trace = measureLoopEvents base s.sp items dataBase scratch.base start records data n := by
    induction n generalizing s prior with
    | zero =>
      obtain ⟨_, here, loaded, live, atCursor, _, _, _, atLink, atSP, _, suffix, frame, header⟩ := ready
      obtain ⟨final, trace, path, count, active, ret, status, memory, stack, _, _, grantsEmpty, canonical⟩ :=
        measure_done_trace here loaded live code atCursor
      exact ⟨final, trace, atLink ▸ path, by simp [count, childIterations], active, ret.trans atLink, status,
        stack.trans atSP, memory.symm ▸ suffix, (fun addr outside => by rw [memory]; exact frame addr outside),
        (fun k => by rw [memory]; exact header k), AccessTrace.of_bounds
          (.no_reads fun e h => (grantsEmpty e h).1)
          (.of_flatMap (List.flatMap_eq_nil_iff.mpr (fun e h => (grantsEmpty e h).2)) (by simp)),
        written_slots_empty (List.flatMap_eq_nil_iff.mpr fun e h => (grantsEmpty e h).2), canonical⟩
    | succ n ih =>
      obtain ⟨bound, here, loaded, live, atCursor, atTable, atData, atScratch, atLink, atSP,
        layout, suffix, frame, header⟩ := ready
      have inside : n < records.size := by omega
      have endBound : n + (recordAt records n).items ≤ records.size := (wf.record n inside).2.1
      have children (_ : (recordAt records n).kind = .list) :
          ChildInputs items scratch.base start (n + 1) (n + (recordAt records n).items) records data s := by
        intro i lower upper
        have inBounds : i < records.size := Nat.lt_of_lt_of_le upper endBound
        exact ⟨(layout.record i inBounds).2.2.2, suffix i lower inBounds,
          layout.readRecord i inBounds 24 (by decide), layout.readSlot i inBounds⟩
      obtain ⟨next, _, loopPC, still, stack, loadedNext, nextTable, nextData, nextScratch,
        nextCursor, nextLink, nextSuffix, unchanged, memory, certified⟩ :=
        measure_iteration wf inside here loaded live atTable atData atScratch atCursor
          (Nat.lt_of_le_of_lt bound countFits) (layout.record n inside) (layout.readRecord n inside)
          (layout.readLeaf n inside) children (fun _ => Nat.lt_of_le_of_lt endBound countFits)
          valid capacity (lengthsFit n inside) suffix (layout.writeSlot n inside)
      have after : Inv n next := by
        refine ⟨by omega, loopPC, loadedNext, still, nextCursor, nextTable.trans atTable,
          nextData.trans atData, nextScratch.trans atScratch, nextLink.trans atLink, stack.trans atSP,
          ?_, nextSuffix, (fun addr outside => (unchanged addr outside).trans (frame addr outside)), ?_⟩
        · rw [memory]
          exact layout.update recordOutside leafOutside valid capacity n inside _
        · intro k
          rw [memory]
          apply Eq.trans (scratch_store_header n _ valid (by unfold scratchSize at capacity; omega) k)
          exact header k
      obtain ⟨head, prefixPath, prefixCount, writes, reads, headActual⟩ := certified (ret := link) code grants
      obtain ⟨final, tail, body, tailCount, active, ret, status, sp, finalSuffix, finalFrame, finalHeader, tailAccess, tailWritten, tailActual⟩ :=
        ih next after (head.flatMap (·.writes) ++ prior) (measure_initialize_suffix initialized writes)
      refine ⟨final, head ++ tail, prefixPath.close body, ?_, active, ret, status, sp, finalSuffix,
        finalFrame, finalHeader, ?_, ?_, ?_⟩
      · rw [List.length_append, childIterations]
        omega
      · exact (measure_iteration_accesses reads initialized (measure_store_writes inside writes)).append tailAccess
      · exact written_slots_add (Nat.zero_le _) writes tailWritten
      · rw [headActual, tailActual, stack, measureLoopEvents, if_pos (lengthsFit n inside), List.append_assoc]
  refine go records.size state ⟨Nat.le_refl _, pc, loaded, running, cursor, table, dataPtr, scratchPtr, savedLink, rfl,
    input, (fun i ge lt => (Nat.not_lt_of_ge ge lt).elim), (fun _ _ => rfl), fun _ => rfl⟩ [] ?_
  intro a h
  obtain ⟨i, lo, hi, _⟩ := h
  omega

end Rlp.ARM64
