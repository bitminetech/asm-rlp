import RlpProofs.ARM64.Measure
import RlpProofs.ARM64.MeasureIteration
import Proofs.ARM64.ImportedZeroPad

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

def recordAddr (items : Addr) (start i lane : Nat) : Addr :=
  items + BitVec.ofNat 64 (start + 32 * i + lane)

def slotAddr (scratch : Region) (i : Nat) : Addr :=
  scratch.base + BitVec.ofNat 64 (8 + 8 * i)

def leafAddr (dataBase : Addr) (records : Array Record) (i : Nat) : Addr :=
  dataBase + BitVec.ofNat 64 (recordAt records i).offset

/-- The memory facts used at the loop head. The inputs and scratch permissions
come from disjoint ABI regions granted to the caller. -/
structure MeasureLoopMemory (items dataBase : Addr) (scratch : Region) (start : Nat)
    (records : Array Record) (data : ByteArray) (mem : Arm64.Memory) : Prop where
  record : ∀ i, i < records.size →
    RecordAt mem.read8 items (start + 32 * i) (recordAt records i)
  readRecord : ∀ i, i < records.size → ∀ lane ∈ [0, 8, 16, 24],
    mem.canRead (recordAddr items start i lane) 8 = true
  readLeaf : ∀ i, i < records.size → (recordAt records i).kind = .bytes →
    (recordAt records i).length = 1 →
    mem.canRead (leafAddr dataBase records i) 1 = true ∧
      (mem.read8 (leafAddr dataBase records i)).toNat = data[(recordAt records i).offset]!.toNat
  readSlot : ∀ i, i < records.size → mem.canRead (slotAddr scratch i) 8 = true
  writeSlot : ∀ i, i < records.size → mem.canWrite (slotAddr scratch i) 8 = true

theorem MeasureLoopMemory.update {items dataBase : Addr} {scratch : Region} {start : Nat}
    {records : Array Record} {data : ByteArray} {mem : Arm64.Memory}
    (input : MeasureLoopMemory items dataBase scratch start records data mem)
    (recordOutside : ∀ i, i < records.size → ∀ lane, lane < 32 →
      ¬scratch.Contains (recordAddr items start i lane))
    (leafOutside : ∀ i, i < records.size → (recordAt records i).kind = .bytes →
      (recordAt records i).length = 1 → ¬scratch.Contains (leafAddr dataBase records i))
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (index : Nat) (inside : index < records.size) (value : Addr) :
    MeasureLoopMemory items dataBase scratch start records data
      (mem.write64 (slotAddr scratch index) value) := by
  have within : 8 + 8 * index + 8 ≤ scratch.bytes := by unfold scratchSize at capacity; omega
  have alive (addr : Addr) (size : Nat) (allowed : mem.canRead addr size = true) :
      (mem.write64 (slotAddr scratch index) value).canRead addr size = true :=
    canRead_write64 _ _ _ _ _ allowed
  have same (addr : Addr) (outside : ¬scratch.Contains addr) :
      (mem.write64 (slotAddr scratch index) value).read8 addr = mem.read8 addr :=
    scratch_store_outside index value valid within outside
  constructor
  · intro i h
    have old := input.record i h
    have field (lane val : Nat) (bound : lane + 8 ≤ 32)
        (word : WordAt mem.read8 items (start + 32 * i + lane) val) :
        WordAt (mem.write64 (slotAddr scratch index) value).read8 items (start + 32 * i + lane) val := by
      refine ⟨word.1, fun k => ?_⟩
      rw [same]
      · exact word.2 k
      · have outside := recordOutside i h (lane + k.val) (by have := k.isLt; omega)
        simpa [recordAddr, Nat.add_assoc] using outside
    exact ⟨by simpa using field 0 _ (by decide) (by simpa using old.1),
      field 8 _ (by decide) old.2.1, field 16 _ (by decide) old.2.2.1,
      field 24 _ (by decide) old.2.2.2⟩
  · intro i h lane member
    exact alive _ 8 (input.readRecord i h lane member)
  · intro i h kind one
    obtain ⟨read, correct⟩ := input.readLeaf i h kind one
    exact ⟨alive _ 1 read, (congrArg BitVec.toNat (same _ (leafOutside i h kind one))).trans correct⟩
  · intro i h
    exact alive _ 8 (input.readSlot i h)
  · intro i h
    change (mem.writeSized .X64 (slotAddr scratch index) value).canWrite (slotAddr scratch i) 8 = true
    rw [canWrite_writeSized]
    exact input.writeSlot i h

/-- Run the entire reverse loop and its return on representable input.
The returned memory contains the independently specified length of each subtree. -/
theorem measure_loop_success {base items dataBase link : Addr} {scratch : Region}
    {start : Nat} {records : Array Record} {data : ByteArray} {state : Arm64.State}
    (wf : WellFormed records data) (countFits : records.size < wordLimit)
    (lengthsFit : ∀ i, i < records.size → subtreeLength records data i < wordLimit)
    (valid : scratch.Valid) (capacity : scratchSize records.size ≤ scratch.bytes)
    (recordOutside : ∀ i, i < records.size → ∀ lane, lane < 32 →
      ¬scratch.Contains (recordAddr items start i lane))
    (leafOutside : ∀ i, i < records.size → (recordAt records i).kind = .bytes →
      (recordAt records i).length = 1 → ¬scratch.Contains (leafAddr dataBase records i))
    (input : MeasureLoopMemory items dataBase scratch start records data state.mem)
    (pc : state.pc = base + 0x270) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 start)
    (dataPtr : state.readReg64 .x5 = dataBase) (scratchPtr : state.readReg64 .x6 = scratch.base + 8)
    (cursor : state.readReg64 .x7 = BitVec.ofNat 64 records.size)
    (savedLink : state.readReg64 .x30 = link) :
    ∃ final, Arm64.Steps (program base) state final ∧ final.status = .Running ∧
      final.pc = link ∧ final.readReg64 .x0 = 0#64 ∧ final.sp = state.sp ∧
      ScratchSuffix final.mem scratch records data 0 ∧
      (∀ addr, ¬scratch.Contains addr → final.mem.read8 addr = state.mem.read8 addr) ∧
      ∀ k : Fin 8, final.mem.read8 (scratch.base + BitVec.ofNat 64 k.val) =
        state.mem.read8 (scratch.base + BitVec.ofNat 64 k.val) := by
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
  have atHead {n s} (h : Inv n s) :
      s.pc = base + 0x270 ∧ (program base).CodeLoaded s.mem ∧
      s.status = .Running ∧ s.readReg64 .x7 = BitVec.ofNat 64 n :=
    ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have iterate {n s} (h : Inv (n + 1) s) :
      ∃ next, Arm64.Steps (program base) s next ∧ Inv n next := by
    obtain ⟨bound, here, code, live, atCursor, atTable, atData, atScratch, atLink,
      atSP, layout, suffix, frame, header⟩ := h
    have inside : n < records.size := by omega
    have endBound (kind : (recordAt records n).kind = .list) :
        n + (recordAt records n).items ≤ records.size := (wf.record n inside).2.1
    have children (kind : (recordAt records n).kind = .list) :
        ChildInputs items scratch.base start (n + 1) (n + (recordAt records n).items) records data s := by
      intro i lower upper
      have inBounds : i < records.size := Nat.lt_of_lt_of_le upper (endBound kind)
      exact ⟨(layout.record i inBounds).2.2.2, suffix i lower inBounds,
        layout.readRecord i inBounds 24 (by decide), layout.readSlot i inBounds⟩
    obtain ⟨next, steps, loopPC, still, stack, loadedNext, nextTable, nextData,
      nextScratch, nextCursor, nextLink, nextSuffix, unchanged, memory, _⟩ :=
      measure_iteration wf inside here code live atTable atData atScratch atCursor
        (Nat.lt_of_le_of_lt bound countFits) (layout.record n inside) (layout.readRecord n inside)
        (layout.readLeaf n inside) children (fun kind => Nat.lt_of_le_of_lt (endBound kind) countFits)
        valid capacity (lengthsFit n inside) suffix (layout.writeSlot n inside)
    refine ⟨next, steps, by omega, loopPC, loadedNext, still, nextCursor, nextTable.trans atTable,
      nextData.trans atData, nextScratch.trans atScratch, nextLink.trans atLink, stack.trans atSP,
      ?_, nextSuffix, (fun addr outside => (unchanged addr outside).trans (frame addr outside)), ?_⟩
    · rw [memory]
      exact layout.update recordOutside leafOutside valid capacity n inside _
    · intro k
      rw [memory]
      apply Eq.trans (scratch_store_header n _ valid (by unfold scratchSize at capacity; omega) k)
      exact header k
  have entry : Inv records.size state :=
    ⟨Nat.le_refl _, pc, loaded, running, cursor, table, dataPtr, scratchPtr, savedLink, rfl,
      input, (fun i ge lt => (Nat.not_lt_of_ge ge lt).elim), (fun _ _ => rfl), fun _ => rfl⟩
  obtain ⟨done, final, established, steps, still, ret, status, memory, stack, _⟩ :=
    measure_loop_then_return Inv atHead iterate entry
  obtain ⟨_, _, _, _, _, _, _, _, retLink, prevSP, _, suffix, frame, header⟩ := established
  exact ⟨final, steps, still, ret.trans retLink, status, stack.trans prevSP,
    memory.symm ▸ suffix, (fun addr outside => by rw [memory]; exact frame addr outside),
    fun k => by rw [memory]; exact header k⟩

end Rlp.ARM64
