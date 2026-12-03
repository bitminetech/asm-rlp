import RlpProofs.ARM64.MeasureChild
import RlpProofs.ARM64.MeasureAccess
import RlpProofs.ChildSum

namespace Rlp.ARM64

open Rlp.Reference Rlp.Layout

def ChildInputs (items scratch : Addr) (itemsOffset cursor stop : Nat)
    (records : Array Record) (data : ByteArray) (state : Arm64.State) : Prop :=
  ∀ i, cursor ≤ i → i < stop →
    WordAt (machineMemory state) items (itemsOffset + 32 * i + 24) (recordAt records i).items ∧
    WordAt (machineMemory state) scratch (8 + 8 * i) (subtreeLength records data i) ∧
    state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * i + 24)) 8 = true ∧
    state.mem.canRead (scratch + BitVec.ofNat 64 (8 + 8 * i)) 8 = true

def childReadable (items scratch : Addr) (itemsOffset recordStart scratchStart stop : Nat) (addr : Addr) : Prop :=
  ∃ i, i < stop ∧
    ((recordStart ≤ i ∧ addr ∈ measureByteRange (items + BitVec.ofNat 64 (itemsOffset + 32 * i + 24)) 8) ∨
      (scratchStart ≤ i ∧ addr ∈ measureByteRange (scratch + BitVec.ofNat 64 (8 + 8 * i)) 8))

/-- Execute the direct-child sum loop on representable arithmetic. Positive
subtree counts drive the actual PC loop, and the running accumulator reaches
the reference child sum before the list header code starts. -/
theorem measure_child_sum {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset cursor stop total : Nat} {records : Array Record} {data : ByteArray}
    (partition : Partition records cursor stop) (stopFits : stop < 2 ^ 64)
    (entry : ChildRegisters base items scratch itemsOffset cursor stop total state)
    (reads : ChildInputs items scratch itemsOffset cursor stop records data state)
    (fits : total + childSum records data cursor stop < wordLimit) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧ after.pc = base + 0x304 ∧
      after.readReg64 .x13 = BitVec.ofNat 64 (total + childSum records data cursor stop) ∧
      KeepsRegs measureRegs state after ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ i, cursor ≤ i → i < stop → ∀ lane, lane < 8 →
          P (items + BitVec.ofNat 64 (itemsOffset + 32 * i + 24 + lane))) →
        (∀ i, cursor ≤ i → i < stop → ∀ lane, lane < 8 →
          P (scratch + BitVec.ofNat 64 (8 + 8 * i + lane))) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧
          trace.length = 2 + 9 * (childIndices records cursor stop).length ∧
          (∀ event ∈ trace, event.writes = []) ∧
          ReadsFrom trace (childReadable items scratch itemsOffset cursor cursor stop) ∧
          trace = measureChildrenEvents base state.sp items scratch itemsOffset records data
            (childIndices records cursor stop) total) := by
  induction partition generalizing state total with
  | done stop =>
    obtain ⟨after, ran, memory, running, stack, registers, next, testedTrace⟩ :=
      measure_child_test entry.pc entry.loaded entry.running
    rw [entry.child, entry.limit, if_pos (Nat.le_refl _)] at next
    have sum : after.readReg64 .x13 = state.readReg64 .x13 := by
      simp [Arm64.State.readReg64, registers]
    refine ⟨after, ran, memory, stack, running, next, ?_, KeepsRegs.of_regfile registers, ?_⟩
    · rw [sum, entry.sum, childSum_done, Nat.add_zero]
    · intro P ret code _ _
      obtain ⟨trace, path, count, allowed, checkedTrace⟩ := testedTrace (ret := ret) code
      refine ⟨trace, path, ?_, (fun e h => (allowed e h).2), .no_reads (fun e h => (allowed e h).1), ?_⟩
      · rw [count, childIndices, if_neg (Nat.lt_irrefl _)]
        rfl
      · rw [childIndices, if_neg (Nat.lt_irrefl _)]
        exact checkedTrace
  | @next cursor limit inside positive rest ih =>
    have restOrdered := rest.ordered
    have more : cursor < limit := by omega
    have ⟨countWord, lengthWord, readRecord, readLength⟩ := reads cursor (Nat.le_refl _) more
    have ⟨oneFits, accounting⟩ :=
      child_add_fits (rs := records) (data := data) (acc := total) more positive rfl fits
    obtain ⟨after, one, memory, stack, updated, kept, oneTrace⟩ := measure_child_iteration entry more
      stopFits oneFits countWord lengthWord readRecord readLength
    have laterReads : ChildInputs items scratch itemsOffset (cursor + (recordAt records cursor).items)
        limit records data after := by
      intro i lower upper
      simpa [machineMemory, memory] using reads i (by omega) upper
    have laterFits : total + subtreeLength records data cursor +
        childSum records data (cursor + (recordAt records cursor).items) limit < wordLimit := by
      rw [accounting]
      exact fits
    obtain ⟨final, steps, frame, finalSP, running, next, result, retained, restTrace⟩ := ih stopFits updated laterReads laterFits
    rw [accounting] at result
    refine ⟨final, steps_then one steps, frame.trans memory, finalSP.trans stack, running, next, result,
      kept.trans retained, ?_⟩
    intro P ret code itemGrant scratchGrant
    obtain ⟨first, head, firstCount, firstReads, firstWrites, headEvents⟩ :=
      oneTrace (ret := ret) code (itemGrant cursor (Nat.le_refl _) more)
        (scratchGrant cursor (Nat.le_refl _) more)
    obtain ⟨tail, rest, tailCount, tailWrites, tailReads, tailEvents⟩ :=
      restTrace (ret := ret) code (fun i lower upper => itemGrant i (by omega) upper)
        (fun i lower upper => scratchGrant i (by omega) upper)
    refine ⟨first ++ tail, head.append rest, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, firstCount, tailCount]
      conv_rhs => rw [childIndices, if_pos more, Nat.max_eq_right positive, List.length_cons]
      omega
    · intro event member
      exact (List.mem_append.mp member).elim (firstWrites event) (tailWrites event)
    · have firstGrant : ReadsFrom first (childReadable items scratch itemsOffset cursor cursor limit) :=
        ReadsFrom.of_flatMap firstReads (fun _ h => ⟨cursor, more,
          (List.mem_append.mp h).elim (fun hh => Or.inr ⟨Nat.le_refl _, hh⟩)
            (fun hh => Or.inl ⟨Nat.le_refl _, hh⟩)⟩)
      apply firstGrant.append (tailReads.mono _)
      intro addr h
      obtain ⟨i, high, read⟩ := h
      exact ⟨i, high, read.elim (fun h => Or.inl ⟨by have := h.1; omega, h.2⟩)
        (fun h => Or.inr ⟨by have := h.1; omega, h.2⟩)⟩
    · rw [headEvents, tailEvents, stack]
      conv_rhs => rw [childIndices, if_pos more, Nat.max_eq_right positive]
      rw [measureChildrenEvents, if_neg (Nat.not_le_of_lt oneFits), List.append_assoc]

end Rlp.ARM64
