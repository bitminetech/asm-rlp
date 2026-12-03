import RlpProofs.ARM64.MeasureCall
import RlpProofs.LayoutTransport

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

/-- After the encode_size stack stores and actual BL, the measurement leaf
inherits its layout and permissions from the original caller's grants. -/
theorem encode_size_measure_entry
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {entryState calleeState : Arm64.State}
    (entry : Rlp.Baseline.Entry target .encodeSize
      (.encodeSize items data scratch output itemsOffset dataOffset records bytes) p auth entryState)
    (pc : calleeState.pc = p.code.base + 0x240)
    (mapped : (program p.code.base).CodeLoaded calleeState.mem)
    (live : calleeState.status = .Running)
    (link : calleeState.readReg64 .x30 = p.code.base + 0x368)
    (arg0 : calleeState.readReg64 .x0 = entryState.readReg64 .x0)
    (arg1 : calleeState.readReg64 .x1 = entryState.readReg64 .x1)
    (arg2 : calleeState.readReg64 .x2 = entryState.readReg64 .x2)
    (keptItems : RegionAgrees items (machineMemory entryState) (machineMemory calleeState))
    (keptData : RegionAgrees data (machineMemory entryState) (machineMemory calleeState))
    (keptScratch : RegionAgrees scratch (machineMemory entryState) (machineMemory calleeState))
    (readPerms : ∀ a, entryState.mem.canRead a 1 = true → calleeState.mem.canRead a 1 = true)
    (writePerms : ∀ a, entryState.mem.canWrite a 1 = true → calleeState.mem.canWrite a 1 = true) :
    MeasureCallEntry (p.footprint (.encodeSize items data scratch output itemsOffset dataOffset records bytes))
      p.code.base (p.code.base + 0x368) items data scratch itemsOffset dataOffset records bytes calleeState := by
  let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
  let P := p.footprint call
  have native : NativeEntry call p auth entryState := entry.2.2.2.2
  obtain ⟨⟨itemLayout, dataLayout, wf, scratchLayout⟩, _⟩ := entry.2.1
  obtain ⟨codeValid, _, _, _, _, separation, _, readable, writable⟩ := entry.2.2.1
  have placedScratch (a : Addr) (h : scratch.Contains a) :=
    writable a (.inr ⟨scratch, by simp [Call.mutableRegions], h⟩)
  have code : CodeProtected P p.code.base := by
    intro off inside
    exact ⟨p.code, by simp [P, Placement.footprint],
      caller_region_contains_offset p.code codeValid off (by rw [native.codeSize]; exact inside)⟩
  refine ⟨⟨itemLayout.transport keptItems, dataLayout.transport keptData, wf,
      scratchLayout.transport keptScratch⟩, pc, mapped, live, code,
    arg0.trans (native.arguments ⟨0, by change 0 < 4; decide⟩),
    arg1.trans (native.arguments ⟨1, by change 1 < 4; decide⟩),
    arg2.trans (native.arguments ⟨2, by change 2 < 4; decide⟩), link, ?_,
    fun a h => readPerms a (native.readable a (placedScratch a h).1),
    fun a h => writePerms a (native.writable a (placedScratch a h).2),
    fun a h => ⟨items, by simp [call, Call.inputs], h⟩,
    fun a h => ⟨data, by simp [call, Call.inputs], h⟩,
    fun a h => ⟨scratch, by simp [call, Call.mutableRegions], h⟩,
    separation.2 scratch (by simp [Call.mutableRegions]) items (by simp [Call.inputs]),
    separation.2 scratch (by simp [Call.mutableRegions]) data (by simp [Call.inputs])⟩
  intro a h
  apply readPerms a
  apply native.readable a
  apply readable a
  rcases h with inp | header
  · exact .inl inp
  · exact .inr (.inl header)

end Rlp.ARM64
