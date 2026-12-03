import RlpProofs.ARM64.EncodeBodyABI
import RlpProofs.ARM64.EncodeRestoreFrame

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

def encodeEvents (base sp frame : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) : List Rlp.Baseline.Event :=
  ((encodeEntryEvents base sp frame ++
    measureCallEvents base frame items data scratch itemsOffset dataOffset records bytes) ++
      encodeBodyEvents base frame items data scratch out itemsOffset dataOffset records bytes) ++
        encodeExitEvents base frame

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- All linked encoder instructions from external ABI entry through the
restored caller continuation produce the portable output. -/
theorem encode_serial
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .encode
      (.encode items data scratch output itemsOffset dataOffset records bytes) p authority state) :
    let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
    ∃ final trace, ProtectedPath (p.footprint call) p.code.base p.returnAddress state trace final ∧
      trace.length ≤ call.instructionBound ∧ returned p state final ∧
      call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧
      trace = encodeEvents p.code.base state.sp p.stack.base items data scratch output itemsOffset dataOffset records bytes ∧
      (∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬output.Contains a →
        final.mem.read8 a = state.mem.read8 a) ∧
      (∀ a, output.Contains a →
        ¬(∃ wire, rlp_encode records bytes scratch.bytes output.bytes = .ok wire ∧
          (Region.mk (output.base+8#64) (16+wire.size)).Contains a) →
        final.mem.read8 a = state.mem.read8 a) ∧
      ∃ middle, middle = measureCallEvents p.code.base p.stack.base items data scratch itemsOffset dataOffset records bytes ∧
        MeasurePublicWriteEffects scratch.Contains scratch records bytes state final middle ∧
        StoredMeasureWords scratch records bytes final middle ∧
        AccessTrace (measureAbiReadable (.measure items data scratch itemsOffset dataOffset records bytes))
          scratch.Contains [] middle ∧
        (∀ e ∈ middle, e.sp = p.stack.base) ∧ callsAndEffects .measure (encodeEntryState p.code.base state) middle := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  let P := p.footprint call
  let callee := encodeEntryState p.code.base state
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨_, stackValid, _, _, _, separation, _, read, _⟩ := entry.2.2.1
  have stackSize : p.stack.bytes = 48 := entry.2.2.2.1
  have allSep : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := separation.1
  have stackScratch := (List.pairwise_cons.mp allSep).1 scratch (by simp)
  have scratchOut := (List.pairwise_cons.mp (List.pairwise_cons.mp allSep).2).1 output (by simp)
  have stackOut := (List.pairwise_cons.mp allSep).1 output (by simp)
  obtain ⟨prologue, began, prologueCost, nested, _, _, _, _, stackBase, outAgree, entryEvents⟩ :=
    encode_linked_call_of_entry entry
  obtain ⟨measured, middle, didMeasure, measureCost, live, resumePC, measuredSP, measuredRegs,
    measuredVectors, mapped, cells, readable, status, measureEvents, ⟨measureWrites, measureWords⟩, measureAccess, measureCalls, measureSP⟩ := encode_measured entry nested
  obtain ⟨body, instructions, didBody, bodyCost, bodyPC, bodyLive, bodyLoaded, result, bodySP, bodyVectors,
    bodyRegs, bodyOutput, bodyReadable, bodyEvents⟩ :=
    encode_body_of_measurement entry nested outAgree status resumePC live mapped measuredRegs cells readable
  have outValid : output.Valid := entry.2.1.2.1
  have footprintOut {a : Addr} (inside : ∃ wire, rlp_encode records bytes scratch.bytes output.bytes = .ok wire ∧
      (Region.mk (output.base+8#64) (16+wire.size)).Contains a) : output.Contains a := by
    obtain ⟨wire, exactWire, located⟩ := inside
    have layoutOut := result
    rw [Call.resultAt, exactWire] at layoutOut
    have room : 24+wire.size ≤ output.bytes := by
      simpa only [Nat.one_mul] using layoutOut.2.1.2.2.2.1
    apply (subregion (start := 8) (len := 16+wire.size) outValid (by omega) (by omega)).2
    exact located
  have wroteOnlyOutput (a : Addr) (outside : ¬output.Contains a) :
      body.mem.read8 a = measured.mem.read8 a := bodyOutput a (fun h => outside (footprintOut h))
  have measuredByte (a : Addr) (outside : ¬scratch.Contains a) :
      measured.mem.read8 a = callee.mem.read8 a := by
    have exactCells : measured.mem.cells a = callee.mem.cells a := cells a outside
    simp only [Arm64.Memory.read8, exactCells]
  have finalSP : body.sp = p.stack.base := bodySP.trans (measuredSP.trans stackBase)
  obtain ⟨calleeMem, calleeSP, calleeVectors, _, _, _, _, _, _, _, _, calleeRegs⟩ :=
    encode_entry_facts state p.code.base
  have frame (i : Nat) (fits : i < 48) : p.stack.Contains (body.sp + BitVec.ofNat 64 i) := by
    rw [finalSP]
    exact caller_region_contains_offset _ stackValid _ (by omega)
  have stackGrant (i : Nat) (fits : i < 48) : P (body.sp+BitVec.ofNat 64 i) :=
    ⟨p.stack, by simp [P, Placement.footprint], frame i fits⟩
  have stackBytes (i : Nat) (fits : i < 48) :
      body.mem.read8 (body.sp+BitVec.ofNat 64 i) = callee.mem.read8 (body.sp+BitVec.ofNat 64 i) := by
    have h := frame i fits
    rw [wroteOnlyOutput _ (fun hout => stackOut _ ⟨h,hout⟩)]
    exact measuredByte _ (fun hs => stackScratch _ ⟨h,hs⟩)
  have stackRead (i : Nat) (fits : i+8 ≤ 48) : body.mem.canRead (body.sp+BitVec.ofNat 64 i) 8 = true := by
    apply bodyReadable
    apply readable
    change (encodeEntryState p.code.base state).mem.canRead _ _ = true
    rw [calleeMem, finalSP]
    apply encode_frame_readable
    exact caller_region_read state.mem p.stack stackValid
      (fun a h => native.readable a (read a (.inr (.inr h)))) i 8 (by omega)
  have stackReads (off : Addr) (listed : off ∈ [0#64, 8#64, 16#64, 24#64, 32#64, 40#64]) :
      body.mem.canRead (body.sp+off) 8 = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact stackRead 0 (by decide)
    · exact stackRead 8 (by decide)
    · exact stackRead 16 (by decide)
    · exact stackRead 24 (by decide)
    · exact stackRead 32 (by decide)
    · exact stackRead 40 (by decide)
  have aligned : body.spAligned = true := by
    have e : body.sp = (encodeFramePushed state).sp :=
      (bodySP.trans (measuredSP.trans calleeSP)).trans (encodeFramePushed_facts state).1.symm
    simpa only [Arm64.State.spAligned,e] using encode_frame_aligned state native.stackAligned
  have reg (i : BitVec 5) (lo : 18 ≤ i.toNat)
      (a : i ≠ 19#5) (b : i ≠ 20#5) (c : i ≠ 21#5) (d : i ≠ 22#5) (e : i ≠ 29#5) (f : i ≠ 30#5) :
      body.readReg64 (.gpr i) = state.readReg64 (.gpr i) := by
    by_cases zero : i = 31#5
    · subst i
      rfl
    have lt := i.isLt
    have below : i.toNat < 31 := by
      have ne : i.toNat ≠ 31 := fun h => zero (BitVec.eq_of_toNat_eq h)
      omega
    let k : Fin 13 := ⟨i.toNat-18, by omega⟩
    have index : BitVec.ofNat 5 (18+k.val) = i := by
      have exactIndex : 18+k.val = i.toNat := by dsimp [k]; omega
      rw [exactIndex]
      simpa only [BitVec.setWidth_eq] using BitVec.ofNat_toNat 5 i
    have equal := congrFun (bodyRegs.trans measuredRegs) k
    change body.readReg64 (.gpr (BitVec.ofNat 5 (18+k.val))) =
      callee.readReg64 (.gpr (BitVec.ofNat 5 (18+k.val))) at equal
    rw [index] at equal
    exact equal.trans (calleeRegs i a b c d e f)
  obtain ⟨final, tail, restore, tailCost, finalPC, finalLive, callerSP, mem, vectors, x0, nv, exitEvents⟩ :=
    encode_restore_frame bodyPC bodyLoaded bodyLive nested.code (bodySP.trans (measuredSP.trans calleeSP))
      aligned stackReads stackGrant stackBytes reg
  rw [native.savedLink] at restore finalPC
  have wellFormed : WellFormed records bytes := entry.2.1.1.2.2.1
  have maxCost := encode_instruction_budget items data scratch output itemsOffset dataOffset wellFormed
  have beforeFrame (a : Addr) (outside : ¬p.stack.Contains a) :
      callee.mem.read8 a = state.mem.read8 a := by
    change (encodeEntryState p.code.base state).mem.read8 a = _
    rw [calleeMem]
    apply encode_frame_outside
    intro i fits eq
    apply outside
    have base : encodeStack state = p.stack.base := calleeSP.symm.trans stackBase
    rw [eq, base]
    exact caller_region_contains_offset _ stackValid _ (by omega)
  have afterScratch (a : Addr) (inside : scratch.Contains a) :
      final.mem.read8 a = measured.mem.read8 a := by
    rw [mem]
    exact wroteOnlyOutput a (fun out => scratchOut a ⟨inside,out⟩)
  refine ⟨final, _, ((began.append didMeasure).append didBody).close restore, ?_,
    ⟨finalLive, finalPC, callerSP, nv, vectors.trans (bodyVectors.trans (measuredVectors.trans calleeVectors))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, prologueCost, tailCost]
    exact Nat.le_trans (by omega) maxCost
  · rw [x0, show machineMemory final = machineMemory body from congrArg Arm64.Memory.read8 mem]
    exact result
  · rw [entryEvents, measureEvents, bodyEvents, exitEvents, measuredSP, stackBase, finalSP]
    rfl
  · intro a outsideStack outsideScratch outsideOut
    rw [mem, wroteOnlyOutput a outsideOut]
    exact (measuredByte a outsideScratch).trans (beforeFrame a outsideStack)
  · intro a inside untouched
    rw [mem, bodyOutput a untouched]
    exact (measuredByte a (fun h => scratchOut a ⟨h,inside⟩)).trans
      (beforeFrame a (fun h => stackOut a ⟨h,inside⟩))
  · have actual : StoredMeasureWords scratch records bytes final middle := by
      intro a wrote
      obtain ⟨i,lane,position,original⟩ := measureWords a wrote
      have enough : scratchSize records.size ≤ scratch.bytes := by
        by_contra! short
        have h := (measureWrites.exactSlots a).mp wrote
        rw [measureCallCutoff, if_pos short] at h
        obtain ⟨j,lo,hi,_⟩ := h
        omega
      have scratchValid : scratch.Valid := entry.2.1.1.2.2.2.1
      refine ⟨i,lane,position,⟨original.1,fun k => ?_⟩⟩
      have location := measure_slot_grant scratchValid enough (records := records) _
        ⟨i.val,Nat.zero_le _,i.isLt,k.val,k.isLt,rfl⟩
      exact (afterScratch _ location).trans (original.2 k)
    refine ⟨middle, by simpa only [stackBase] using measureEvents, ⟨measureWrites.exactSlots, ?_, ?_⟩,
      actual, measureAccess, ?_, measureCalls⟩
    · intro a inside unwritten
      exact (afterScratch a inside).trans ((measureWrites.unchanged a (nested.scratchGrant a inside) unwritten).trans
        (beforeFrame a (fun stack => stackScratch a ⟨stack,inside⟩)))
    · intro a wrote
      obtain ⟨e, member, written⟩ := List.mem_flatMap.mp wrote
      have within := measureAccess.writes e member a written
      obtain ⟨i, lane, locate, value⟩ := measureWrites.value a wrote
      exact ⟨i,lane,locate,(afterScratch a within).trans value⟩
    · simpa only [stackBase] using measureSP

end Rlp.ARM64
