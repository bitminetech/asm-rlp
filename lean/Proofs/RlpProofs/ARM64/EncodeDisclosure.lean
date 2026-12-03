import RlpProofs.ARM64.EncodeProfile

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Event Placement)
open Crypto.Baseline (Region Authority)

/-- The linked encoder discloses only its actual output extent and measured
lengths, preserving the architectural nonvolatile registers and SIMD state. -/
theorem encode_disclosures
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {state final : Arm64.State} {middle : List Event}
    (entry : Rlp.Baseline.Entry target .encode
      (.encode items data scratch output itemsOffset dataOffset records bytes) p auth state)
    (result : (Call.encode items data scratch output itemsOffset dataOffset records bytes).resultAt
        (machineMemory final) (final.readReg64 .x0).toNat)
    (nv : nonvolatile final = nonvolatile state) (simd : final.vregs = state.vregs)
    (observations : middle = measureCallEvents p.code.base p.stack.base items data scratch itemsOffset dataOffset records bytes)
    (measured : StoredMeasureWords scratch records bytes final middle)
    (effects : MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle) :
    disclosures (.encode items data scratch output itemsOffset dataOffset records bytes) state final
      (encodeEvents p.code.base state.sp p.stack.base items data scratch output itemsOffset dataOffset records bytes) := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  have native : NativeEntry call p auth state := entry.2.2.2.2
  obtain ⟨⟨_,_,wf,scratchAt⟩,outputAt⟩ := entry.2.1
  obtain ⟨_, stackValid, _, _, _, sep, _, _, _⟩ := entry.2.2.1
  have size : p.stack.bytes = 48 := entry.2.2.2.1
  have frame : p.stack.base = state.sp - 48#64 := by
    rw [native.stackTop, size]
    exact (BitVec.add_sub_cancel p.stack.base 48#64).symm
  have pairwise : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := sep.1
  have stackApart := (List.pairwise_cons.mp pairwise).1 scratch (by simp)
  have outApart := (List.pairwise_cons.mp (List.pairwise_cons.mp pairwise).2).1 output (by simp)
  have entryStores := encode_entry_writes_stack p.code.base state.sp p.stack stackValid size
  have bodyStores := encode_body_writes (base:=p.code.base) (sp:=p.stack.base)
    (items:=items) (data:=data) (scratch:=scratch) (itemsOffset:=itemsOffset) (dataOffset:=dataOffset) wf outputAt.1
  have exitStores : WritesTo (encodeExitEvents p.code.base p.stack.base) (fun _ => False) :=
    .of_flatMap (by rfl : (encodeExitEvents p.code.base p.stack.base).flatMap (·.writes) = []) (by simp)
  have capacity (a : Addr) (wrote : a ∈ middle.flatMap (·.writes)) :
      scratchSize records.size ≤ scratch.bytes := by
    by_contra! short
    have range := (effects.exactSlots a).mp wrote
    rw [measureCallCutoff, if_pos short] at range
    obtain ⟨i,lo,hi,_⟩ := range
    omega
  refine ⟨result,nv,simd,?_,?_⟩
  · intro event hm addr wrote inside
    simp only [encodeEvents, ← observations, List.mem_append, or_assoc] at hm
    rcases hm with entryEvent | measureEvent | bodyEvent | exitEvent
    · exact (stackApart addr ⟨entryStores event entryEvent addr wrote, inside⟩).elim
    · have written := List.mem_flatMap.mpr ⟨event,measureEvent,wrote⟩
      obtain ⟨i,lane,position,word⟩ := measured addr written
      have room := capacity addr written
      have fits : 8+8*i.val+8 ≤ scratch.bytes := by
        unfold scratchSize at room
        have := i.isLt
        omega
      refine ⟨i, ?_, ?_⟩
      · have valid : (Region.mk (scratch.base+BitVec.ofNat 64 (8+8*i.val)) 8).Valid :=
          (subregion scratchAt.1 fits (by decide : 0 < 8)).1
        have cell := caller_region_contains_offset _ valid lane.val lane.isLt
        rw [position]
        simpa only [BitVec.ofNat_add, BitVec.add_assoc] using cell
      · have bound : i.val < (lengths records bytes).size := by simpa only [lengths_size] using i.isLt
        simpa [subtreeLength, getElem!_pos (lengths records bytes) i.val bound,
          Array.getElem?_eq_getElem bound] using word
    · exact (outApart addr ⟨inside, (bodyStores event bodyEvent addr wrote).1⟩).elim
    · exact (exitStores event exitEvent addr wrote).elim
  · intro event hm addr wrote
    simp only [encodeEvents, ← observations, List.mem_append, or_assoc] at hm
    rcases hm with entryEvent | measureEvent | bodyEvent | exitEvent
    · left
      change (Region.mk (state.sp-48#64) 48).Contains addr
      rw [← frame, ← size]
      exact entryStores event entryEvent addr wrote
    · right; right
      have written := List.mem_flatMap.mpr ⟨event,measureEvent,wrote⟩
      obtain ⟨i,lane,location,_⟩ := measured addr written
      have room := capacity addr written
      have bound : 8*i.val+lane.val < scratch.bytes-8 := by
        unfold scratchSize at room
        have := i.isLt
        have := lane.isLt
        omega
      have valid : (Region.mk (scratch.base+8#64) (scratch.bytes-8)).Valid :=
        (subregion scratchAt.1 (by omega) (by omega)).1
      rw [location, Nat.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact caller_region_contains_offset _ valid _ bound
    · right; left
      obtain ⟨wire,encoded,location⟩ := (bodyStores event bodyEvent addr wrote).2
      change ∃ r : Region, r ∈ (match rlp_encode records bytes scratch.bytes output.bytes with
        | .ok b => [Region.mk (output.base + 8#64) (16 + b.size)] | .error _ => []) ∧ r.Contains addr
      rw [encoded]
      exact ⟨_, by simp, location⟩
    · exact (exitStores event exitEvent addr wrote).elim

end Rlp.ARM64
