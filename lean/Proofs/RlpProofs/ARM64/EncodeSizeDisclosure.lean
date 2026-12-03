import RlpProofs.ARM64.EncodeSizeSafe

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event Placement)
open Crypto.Baseline (Region Authority)

theorem encode_size_disclosures
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {state final : Arm64.State} {middle : List Event}
    (entry : Rlp.Baseline.Entry target .encodeSize
      (.encodeSize items data scratch output itemsOffset dataOffset records bytes) p auth state)
    (result : (Call.encodeSize items data scratch output itemsOffset dataOffset records bytes).resultAt
        (machineMemory final) (final.readReg64 .x0).toNat)
    (nv : nonvolatile final = nonvolatile state) (simd : final.vregs = state.vregs)
    (measured : StoredMeasureWords scratch records bytes final middle)
    (measureEffects : MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle) :
    disclosures (.encodeSize items data scratch output itemsOffset dataOffset records bytes) state final
      (((encodeSizeEntryEvents p.code.base state.sp p.stack.base ++ middle) ++
        encodeSizeResultEvents p.code.base p.stack.base scratch output.base records bytes) ++
        encodeSizeExitEvents p.code.base state.sp p.stack.base) := by
  let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
  let start := encodeSizeEntryEvents p.code.base state.sp p.stack.base
  let body := encodeSizeResultEvents p.code.base p.stack.base scratch output.base records bytes
  let finish := encodeSizeExitEvents p.code.base state.sp p.stack.base
  have native : NativeEntry call p auth state := entry.2.2.2.2
  obtain ⟨⟨_, _, _, scratchAt⟩, outputValid, _, outputSize⟩ := entry.2.1
  obtain ⟨_, stackValid, _, _, _, sep, _, _, _⟩ := entry.2.2.1
  have size : p.stack.bytes = 32 := entry.2.2.2.1
  have frame : p.stack.base = state.sp - 32#64 := by
    rw [native.stackTop, size]
    exact (BitVec.add_sub_cancel p.stack.base 32#64).symm
  have pairwise : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := sep.1
  have frameApart := (List.pairwise_cons.mp pairwise).1 scratch (by simp)
  have outputApart := (List.pairwise_cons.mp (List.pairwise_cons.mp pairwise).2).1 output (by simp)
  have headWrites : WritesTo start p.stack.Contains :=
    encode_size_entry_writes _ _ _ stackValid size
  have bodyWrites := encode_size_compute_writes p.code.base p.stack.base scratch output outputValid outputSize records bytes
  have noExit := encode_size_exit_writes p.code.base state.sp p.stack.base
  have recordSlot (event : Event) (member : event ∈ middle) (addr : Addr) (wrote : addr ∈ event.writes) :
      ∃ i : Fin records.size, ∃ lane : Fin 8,
        addr = scratch.base + BitVec.ofNat 64 (8 + 8 * i.val + lane.val) ∧
        WordAt (machineMemory final) scratch.base (8 + 8 * i.val) (subtreeLength records bytes i.val) :=
    measured addr (List.mem_flatMap.mpr ⟨event, member, wrote⟩)
  have capacity (event : Event) (member : event ∈ middle) (addr : Addr) (wrote : addr ∈ event.writes) :
      scratchSize records.size ≤ scratch.bytes := by
    have written := List.mem_flatMap.mpr ⟨event, member, wrote⟩
    by_contra! short
    have slots := (measureEffects.exactSlots addr).mp written
    rw [measureCallCutoff, if_pos short] at slots
    obtain ⟨i, lower, upper, _⟩ := slots
    omega
  have slotFits (enough : scratchSize records.size ≤ scratch.bytes) (i : Fin records.size) :
      8 + 8 * i.val + 8 ≤ scratch.bytes := by
    have inside := i.isLt
    unfold scratchSize at enough
    omega
  refine ⟨result, nv, simd, ?_, ?_⟩
  · intro event member addr write inside
    simp only [List.mem_append, or_assoc] at member
    rcases member with startEvent | measureEvent | bodyEvent | finalEvent
    · exact (frameApart addr ⟨headWrites event startEvent addr write, inside⟩).elim
    · obtain ⟨i, lane, position, word⟩ := recordSlot event measureEvent addr write
      refine ⟨i, ?_, ?_⟩
      · have fits := slotFits (capacity event measureEvent addr write) i
        have slotValid : (Region.mk (scratch.base + BitVec.ofNat 64 (8 + 8 * i.val)) 8).Valid :=
          (subregion scratchAt.1 fits (by decide : 0 < 8)).1
        have insideSlot := caller_region_contains_offset _ slotValid lane.val lane.isLt
        rw [position]
        simpa only [BitVec.ofNat_add, BitVec.add_assoc] using insideSlot
      · have insideLength : i.val < (lengths records bytes).size := by simpa only [lengths_size] using i.isLt
        simpa [subtreeLength, getElem!_pos (lengths records bytes) i.val insideLength,
          Array.getElem?_eq_getElem insideLength] using word
    · obtain ⟨_, _, out⟩ := bodyWrites event bodyEvent addr write
      exact (outputApart addr ⟨inside, out⟩).elim
    · exact (noExit event finalEvent addr write).elim
  · intro event member addr write
    simp only [List.mem_append, or_assoc] at member
    rcases member with startEvent | measureEvent | bodyEvent | finalEvent
    · left
      change (Region.mk (state.sp - 32#64) 32).Contains addr
      rw [← frame, ← size]
      exact headWrites event startEvent addr write
    · obtain ⟨i, lane, position, word⟩ := recordSlot event measureEvent addr write
      right; right
      have fits := slotFits (capacity event measureEvent addr write) i
      have span : 8 * i.val + lane.val < scratch.bytes - 8 := by
        have width := lane.isLt
        omega
      have outputValid : (Region.mk (scratch.base + 8#64) (scratch.bytes - 8)).Valid :=
        (subregion scratchAt.1 (by omega) (by omega)).1
      rw [position, Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact caller_region_contains_offset _ outputValid _ span
    · obtain ⟨length, success, out⟩ := bodyWrites event bodyEvent addr write
      right; left
      change ∃ r ∈ (match rlp_encode_size records bytes scratch.bytes with
        | .ok _ => [output] | .error _ => []), r.Contains addr
      rw [success]
      exact ⟨output, by simp, out⟩
    · exact (noExit event finalEvent addr write).elim

end Rlp.ARM64
