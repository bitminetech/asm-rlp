import RlpProofs.ARM64.EncodeStarted
import RlpProofs.ARM64.EncodeMeasured
import RlpProofs.ARM64.EncodeSuccessBody
import RlpProofs.ARM64.EncodeRefusal
import RlpProofs.LayoutTransport

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

def encodeBodyEvents (base sp : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) : List Rlp.Baseline.Event :=
  if EncodeAdmittedBySize records bytes scratch.bytes out.bytes then
    encodeSuccessEvents base sp items data scratch out itemsOffset dataOffset records bytes
  else encodeRefusalEvents base sp scratch.base out.base records bytes scratch.bytes

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
/-- The wrapper's output and the borrowed input layout remain intact after
the nested measure call. The following native body can use either sizing
outcome, and receives the same byte grants for its machine accesses. -/
theorem encode_body_of_measurement
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .encode
      (.encode items data scratch output itemsOffset dataOffset records bytes) p authority state)
    (nested : MeasureCallEntry (p.footprint (.encode items data scratch output itemsOffset dataOffset records bytes))
      p.code.base (p.code.base+0x3b4#64) items data scratch itemsOffset dataOffset records bytes
      (encodeEntryState p.code.base state))
    (outUnchanged : RegionAgrees output (machineMemory state) (machineMemory (encodeEntryState p.code.base state)))
    (measured : EncodeSizeMeasureResult scratch records bytes s)
    (returnPC : s.pc = p.code.base+0x3b4#64) (running : s.status = .Running)
    (mapped : (program p.code.base).CodeLoaded s.mem)
    (regs : nonvolatile s = nonvolatile (encodeEntryState p.code.base state))
    (cells : ∀ a, ¬scratch.Contains a →
      s.mem.cells a = (encodeEntryState p.code.base state).mem.cells a)
    (readability : ∀ a n, (encodeEntryState p.code.base state).mem.canRead a n = true →
      s.mem.canRead a n = true) :
    let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
    ∃ after trace, ProtectedPrefix (p.footprint call) p.code.base p.returnAddress s trace after ∧
      trace.length ≤ 21 + ((List.range' 0 records.size).map (encodeRecordCost records)).sum ∧
      after.pc = p.code.base+0x518#64 ∧ after.status = .Running ∧
      (program p.code.base).CodeLoaded after.mem ∧ call.resultAt (machineMemory after) (after.readReg64 .x0).toNat ∧
      after.sp = s.sp ∧ after.vregs = s.vregs ∧ nonvolatile after = nonvolatile s ∧
      (∀ a, ¬(∃ wire, rlp_encode records bytes scratch.bytes output.bytes = .ok wire ∧
        (Region.mk (output.base+8#64) (16+wire.size)).Contains a) →
        after.mem.read8 a = s.mem.read8 a) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeBodyEvents p.code.base s.sp items data scratch output itemsOffset dataOffset records bytes := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  let P := p.footprint call
  let callee := encodeEntryState p.code.base state
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨⟨itemsAt, dataAt, wf, scratchAt⟩, outputAt⟩ := entry.2.1
  obtain ⟨_, _, _, _, _, separation, _, access, write⟩ := entry.2.2.1
  have allSep : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := separation.1
  have scratchOut := (List.pairwise_cons.mp (List.pairwise_cons.mp allSep).2).1 output (by simp)
  have outItems := separation.2 output (by simp [call,Call.mutableRegions]) items (by simp [call,Call.inputs])
  have outData := separation.2 output (by simp [call,Call.mutableRegions]) data (by simp [call,Call.inputs])
  have rItemsHeader : ∀ a, (Region.mk items.base 24).Contains a → s.mem.canRead a 1 = true :=
    fun a h => readability a 1 (nested.readable a (.inl (.inl (.inl h))))
  have rItems : ∀ a, (Region.mk (items.base+BitVec.ofNat 64 itemsOffset) (32*records.size)).Contains a →
      s.mem.canRead a 1 = true :=
    fun a h => readability a 1 (nested.readable a (.inl (.inl (.inr h))))
  have rDataHeader : ∀ a, (Region.mk data.base 24).Contains a → s.mem.canRead a 1 = true :=
    fun a h => readability a 1 (nested.readable a (.inl (.inr (.inl h))))
  have rData : ∀ a, (Region.mk (data.base+BitVec.ofNat 64 dataOffset) bytes.size).Contains a →
      s.mem.canRead a 1 = true :=
    fun a h => readability a 1 (nested.readable a (.inl (.inr (.inr (by simpa using h)))))
  have rScratch : ∀ a, scratch.Contains a → s.mem.canRead a 1 = true :=
    fun a h => readability a 1 (nested.scratchRead a h)
  have outGrant : ∀ a, output.Contains a → P a := fun a h =>
    ⟨output, by simp [P, call, Placement.footprint, Call.inputs, Call.mutableRegions], h⟩
  have outCells (a : Addr) (h : output.Contains a) :
      s.mem.cells a = callee.mem.cells a :=
    cells a (fun x => scratchOut a ⟨x,h⟩)
  have layoutOut : Sized (machineMemory s) output := by
    apply outputAt.transport
    intro a h
    exact (outUnchanged a h).trans (by change callee.mem.read8 a = s.mem.read8 a; simp only [Arm64.Memory.read8, outCells a h])
  have outputHeaderValid : (Region.mk output.base 8).Valid := by
    have h := (subregion (start := 0) outputAt.1 (len := 8) (by simpa using outputAt.2.2.1) (by decide)).1
    simpa using h
  have rOut (a : Addr) (h : (Region.mk output.base 8).Contains a) : s.mem.canRead a 1 = true := by
    apply readability
    change (encodeEntryState p.code.base state).mem.canRead a 1 = true
    rw [(encode_entry_facts state p.code.base).1]
    apply encode_frame_readable
    exact native.readable a (access a (.inr (.inl (.inr h))))
  have wOut (a : Addr) (h : output.Contains a) : s.mem.canWrite a 1 = true := by
    have initialWrite : callee.mem.canWrite a 1 = true := by
      change (encodeEntryState p.code.base state).mem.canWrite a 1 = true
      rw [(encode_entry_facts state p.code.base).1, encode_frame_writable]
      exact native.writable a (write a (.inr ⟨output, by simp [Call.mutableRegions], h⟩)).2
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, outCells a h] using initialWrite
  have inputMemory {r : Region} (away : scratch.Disjoint r) :
      RegionAgrees r (machineMemory callee) (machineMemory s) := by
    intro a ha
    change callee.mem.read8 a = s.mem.read8 a
    have agrees : s.mem.cells a = callee.mem.cells a := cells a (fun hs => away a ⟨hs,ha⟩)
    simp only [Arm64.Memory.read8, agrees]
  have itemLayout := nested.layout.1.transport (inputMemory nested.apartItems)
  have dataLayout := nested.layout.2.1.transport (inputMemory nested.apartData)
  obtain ⟨_, _, _, _, _, _, _, a19, a20, a21, a22, _⟩ := encode_entry_facts state p.code.base
  have itemPtr : s.readReg64 .x19 = items.base :=
    (congrFun regs (1 : Fin 13)).trans (a19.trans (native.arguments ⟨0,by change 0 < 4; decide⟩))
  have dataPtr : s.readReg64 .x20 = data.base :=
    (congrFun regs (2 : Fin 13)).trans (a20.trans (native.arguments ⟨1,by change 1 < 4; decide⟩))
  have scratchPtr : s.readReg64 .x21 = scratch.base :=
    (congrFun regs (3 : Fin 13)).trans (a21.trans (native.arguments ⟨2,by change 2 < 4; decide⟩))
  have outPtr : s.readReg64 .x22 = output.base :=
    (congrFun regs (4 : Fin 13)).trans (a22.trans (native.arguments ⟨3,by change 3 < 4; decide⟩))
  by_cases admitSize : EncodeAdmittedBySize records bytes scratch.bytes output.bytes
  · obtain ⟨enough, fits, capacity⟩ := admitSize
    have noSmall : ¬scratch.bytes < scratchSize records.size := by omega
    have noOverflow : ¬wordLimit ≤ subtreeLength records bytes 0 := by omega
    have ok : s.readReg64 .x0 = 0#64 ∧ ScratchSuffix s.mem scratch records bytes 0 := by
      simpa only [EncodeSizeMeasureResult, if_neg noSmall, if_neg noOverflow] using measured
    obtain ⟨after, trace, path, cost, next, live, code, _, result, sp, simd, nv, writes, permissions, events⟩ :=
      encode_success_body wf enough fits capacity ok.2 returnPC mapped running nested.code ok.1
        itemPtr dataPtr scratchPtr outPtr itemLayout dataLayout layoutOut scratchAt.1
        outItems outData (fun a h => scratchOut a ⟨h.2,h.1⟩) rItemsHeader rItems rDataHeader rData rScratch rOut wOut
        nested.itemsGrant nested.dataGrant nested.scratchGrant outGrant
    refine ⟨after,trace,path,cost,next,live,code,result,sp,simd,nv,?_,permissions,?_⟩
    · intro a outside
      apply writes
      intro lane lo hi same
      obtain ⟨wire, encoded, _, wireSize⟩ := encode_complete wf scratch.bytes output.bytes enough fits capacity
      have extent : (Region.mk (output.base+8#64) (16+wire.size)).Valid :=
        (subregion (start := 8) outputAt.1 (by omega) (by omega)).1
      apply outside
      refine ⟨wire,encoded,?_⟩
      have position : output.base+BitVec.ofNat 64 lane =
          (output.base+8#64)+BitVec.ofNat 64 (lane-8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo]
      rw [same,position]
      exact caller_region_contains_offset _ extent _ (by change lane-8 < 16+wire.size; omega)
    · simpa only [encodeBodyEvents, if_pos (show EncodeAdmittedBySize records bytes scratch.bytes output.bytes from
        ⟨enough,fits,capacity⟩)] using events
  · have rSlot (room : scratchSize records.size ≤ scratch.bytes) :
        s.mem.canRead (scratch.base+8#64) 8 = true :=
      caller_region_read _ scratch scratchAt.1 rScratch 8 8 (by
        have := wf.nonempty
        unfold scratchSize at room
        omega)
    have ownSlot (room : scratchSize records.size ≤ scratch.bytes) (i : Nat) (hi : i < 8) :
        P (scratch.base+8#64+BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact nested.scratchGrant _ (caller_region_contains_offset _ scratchAt.1 _ (by
        have := wf.nonempty
        unfold scratchSize at room
        omega))
    have rCap : s.mem.canRead output.base 8 = true := by
      simpa using caller_region_read s.mem _ outputHeaderValid rOut 0 8 (by change 0 + 8 ≤ 8; decide)
    obtain ⟨after, trace, error, path, cost, atExit, live, code, kept, mem, sp, vectors, status, failed, observations⟩ :=
      encode_refusal wf.nonempty admitSize measured returnPC mapped running nested.code scratchPtr outPtr
        layoutOut rSlot rCap ownSlot (fun i h =>
          outGrant _ (caller_region_contains_offset _ outputAt.1 _ (by have := outputAt.2.2.1; omega)))
    refine ⟨after, trace, path, by omega, atExit, live, code, ?_, sp, vectors, kept, ?_, ?_, ?_⟩
    · simp only [call, Call.resultAt, failed, status]
      cases error <;> rfl
    · intro a _
      rw [mem]
    · intro a n h
      exact mem.symm ▸ h
    · simpa only [encodeBodyEvents, if_neg admitSize] using observations

end Rlp.ARM64
