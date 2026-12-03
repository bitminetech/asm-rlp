import RlpProofs.ARM64.EncodeBodyABI
import RlpProofs.ARM64.EncodeRestoreFrame

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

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
      (∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬output.Contains a →
        final.mem.read8 a = state.mem.read8 a) := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  let P := p.footprint call
  let callee := encodeEntryState p.code.base state
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨_, stackValid, _, _, _, separation, _, read, _⟩ := entry.2.2.1
  have stackSize : p.stack.bytes = 48 := entry.2.2.2.1
  have allSep : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := separation.1
  have stackScratch := (List.pairwise_cons.mp allSep).1 scratch (by simp)
  have stackOut := (List.pairwise_cons.mp allSep).1 output (by simp)
  obtain ⟨prologue, began, prologueCost, nested, _, _, _, _, stackBase, outAgree, _⟩ :=
    encode_linked_call_of_entry entry
  obtain ⟨measured, middle, didMeasure, measureCost, live, resumePC, measuredSP, measuredRegs,
    measuredVectors, mapped, cells, readable, status, _, _⟩ := encode_measured entry nested
  obtain ⟨body, instructions, didBody, bodyCost, bodyPC, bodyLive, bodyLoaded, result, bodySP, bodyVectors,
    bodyRegs, wroteOnlyOutput, bodyReadable⟩ :=
    encode_body_of_measurement entry nested outAgree status resumePC live mapped measuredRegs cells readable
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
    simp only [Arm64.Memory.read8, cells _ (fun hs => stackScratch _ ⟨h,hs⟩)]
  have stackRead (i : Nat) (fits : i+8 ≤ 48) : body.mem.canRead (body.sp+BitVec.ofNat 64 i) 8 = true := by
    apply bodyReadable
    apply readable
    change (encodeEntryState p.code.base state).mem.canRead _ _ = true
    rw [calleeMem, finalSP]
    apply encode_frame_readable
    exact caller_region_read state.mem p.stack stackValid
      (fun a h => native.readable a (read a (.inr h))) i 8 (by omega)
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
    have lt := i.isLt
    let k : Fin 13 := ⟨i.toNat-18, by omega⟩
    have index : BitVec.ofNat 5 (18+k.val) = i := by
      have exactIndex : 18+k.val = i.toNat := by dsimp [k]; omega
      rw [exactIndex, BitVec.ofNat_toNat]
    have equal := congrFun (bodyRegs.trans measuredRegs) k
    change body.readReg64 (.gpr (BitVec.ofNat 5 (18+k.val))) =
      callee.readReg64 (.gpr (BitVec.ofNat 5 (18+k.val))) at equal
    rw [index] at equal
    exact equal.trans (calleeRegs i a b c d e f)
  obtain ⟨final, tail, restore, tailCost, finalPC, finalLive, callerSP, mem, vectors, x0, nv, _⟩ :=
    encode_restore_frame bodyPC bodyLoaded bodyLive nested.code (bodySP.trans (measuredSP.trans calleeSP))
      aligned stackReads stackGrant stackBytes reg
  rw [native.savedLink] at restore finalPC
  have wellFormed : WellFormed records bytes := entry.2.1.1.2.2.1
  have maxCost := encode_instruction_budget items data scratch output itemsOffset dataOffset wellFormed
  refine ⟨final, _, ((began.append didMeasure).append didBody).close restore, ?_,
    ⟨finalLive, finalPC, callerSP, nv, vectors.trans (bodyVectors.trans (measuredVectors.trans calleeVectors))⟩, ?_, ?_⟩
  · simp only [List.length_append, prologueCost, tailCost]
    exact Nat.le_trans (by omega) maxCost
  · rw [x0, show machineMemory final = machineMemory body from congrArg Arm64.Memory.read8 mem]
    exact result
  · intro a outsideStack outsideScratch outsideOut
    rw [mem, wroteOnlyOutput a outsideOut]
    have same : measured.mem.read8 a = callee.mem.read8 a := by
      simp only [Arm64.Memory.read8, cells a outsideScratch]
    rw [same, calleeMem]
    apply encode_frame_outside
    intro i fits eq
    apply outsideStack
    have base : encodeStack state = p.stack.base := calleeSP.symm.trans stackBase
    rw [eq, base]
    exact caller_region_contains_offset _ stackValid _ (by omega)

end Rlp.ARM64
