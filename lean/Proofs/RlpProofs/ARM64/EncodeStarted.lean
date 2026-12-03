import RlpProofs.ARM64.EncodeEntryFacts
import RlpProofs.ARM64.EncodeCall
import Proofs.ARM64.ImportedPaddingFinish

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

theorem encode_frame_readable (m : Arm64.Memory) (sp x29 x30 x19 x20 x21 x22 a : Addr)
    (n : Nat) (read : m.canRead a n = true) :
    (encodeFrameMemory m sp x29 x30 x19 x20 x21 x22).canRead a n = true := by
  unfold encodeFrameMemory writePair
  iterate 6 apply canRead_write64
  exact read

theorem encode_frame_writable (m : Arm64.Memory) (sp x29 x30 x19 x20 x21 x22 a : Addr) (n : Nat) :
    (encodeFrameMemory m sp x29 x30 x19 x20 x21 x22).canWrite a n = m.canWrite a n := by
  simp only [encodeFrameMemory, writePair, canWrite_write64]

theorem encode_frame_outside (m : Arm64.Memory) (sp x29 x30 x19 x20 x21 x22 a : Addr)
    (outside : ∀ i, i < 48 → a ≠ sp + BitVec.ofNat 64 i) :
    (encodeFrameMemory m sp x29 x30 x19 x20 x21 x22).read8 a = m.read8 a := by
  have absent (off : Nat) (fits : off + 8 ≤ 48) (lane : Fin 8) :
      a ≠ sp + BitVec.ofNat 64 off + BitVec.ofNat 64 lane.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside _ (by have := lane.isLt; omega)
  unfold encodeFrameMemory writePair
  simp only [BitVec.add_assoc, show 32#64 + (8 : Addr) = 40#64 from rfl,
    show 16#64 + (8 : Addr) = 24#64 from rfl]
  rw [read8_write64_outside_ne _ _ _ _ (absent 40 (by decide)),
    read8_write64_outside_ne _ _ _ _ (absent 32 (by decide)),
    read8_write64_outside_ne _ _ _ _ (absent 24 (by decide)),
    read8_write64_outside_ne _ _ _ _ (absent 16 (by decide)),
    show (m.write64 sp x29).write64 (sp + (8 : Addr)) x30 =
        (m.write64 sp x29).write64 (sp+8#64) x30 from rfl,
    read8_write64_outside_ne _ _ _ _ (absent 8 (by decide)),
    read8_write64_outside_ne _ _ _ _ (by
      intro lane
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using absent 0 (by decide) lane)]

theorem encode_frame_aligned (s : Arm64.State) (aligned : s.spAligned = true) :
    (encodeFramePushed s).spAligned = true := by
  unfold Arm64.State.spAligned at aligned ⊢
  rw [(encodeFramePushed_facts s).1]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  have low := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
  simp only [BitVec.toNat_and] at low ⊢
  change (s.sp.toNat &&& (2^4-1)) = 0 at low
  change ((s.sp + (-48#64)).toNat &&& (2^4-1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod] at low ⊢
  rw [BitVec.toNat_add, show (-48#64).toNat = 18446744073709551568 from rfl]
  omega

set_option maxRecDepth 16384 in
/-- Public caller placement grants the concrete 48-byte stack prologue,
preserves all borrowed arguments, and establishes the linked measurement call. -/
theorem encode_linked_call_of_entry
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .encode
      (.encode items data scratch output itemsOffset dataOffset records bytes) p authority state) :
    let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
    let after := encodeEntryState p.code.base state
    ∃ trace, ProtectedPrefix (p.footprint call) p.code.base p.returnAddress state trace after ∧
      trace.length = 9 ∧
      MeasureCallEntry (p.footprint call) p.code.base (p.code.base + 0x3b4#64)
        items data scratch itemsOffset dataOffset records bytes after ∧
      after.readReg64 .x19 = items.base ∧ after.readReg64 .x20 = data.base ∧
      after.readReg64 .x21 = scratch.base ∧ after.readReg64 .x22 = output.base ∧
      after.sp = p.stack.base ∧ RegionAgrees output (machineMemory state) (machineMemory after) ∧
      trace = encodeEntryEvents p.code.base state.sp p.stack.base := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  let after := encodeEntryState p.code.base state
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨validCode, validStack, _, _, _, sep, _, _, writes⟩ := entry.2.2.1
  have size : p.stack.bytes = 48 := entry.2.2.2.1
  have stack : encodeStack state = p.stack.base := by
    unfold encodeStack
    rw [native.stackTop, size, BitVec.add_assoc]
    simpa only [show BitVec.ofNat 64 48 + (-48#64) = 0#64 from rfl, BitVec.add_zero]
  have code : CodeProtected (p.footprint call) p.code.base := by
    intro i inside
    exact ⟨p.code, by simp [Placement.footprint],
      caller_region_contains_offset p.code validCode i (native.codeSize.symm ▸ inside)⟩
  have own (i : Nat) (inside : i < 48) : p.footprint call (encodeStack state + BitVec.ofNat 64 i) := by
    rw [stack]
    exact ⟨p.stack, by simp [Placement.footprint],
      caller_region_contains_offset p.stack validStack i (by omega)⟩
  have writable (offset : Nat) (fits : offset+8 ≤ 48) :
      state.mem.canWrite (encodeStack state + BitVec.ofNat 64 offset) 8 = true := by
    rw [stack]
    exact caller_region_write state.mem p.stack validStack
      (fun a h => native.writable a (writes a (.inl h)).2) _ 8 (by omega)
  have readiness (a : Addr) (listed : a ∈ [0#64, 8#64, 16#64, 24#64, 32#64, 40#64]) :
      state.mem.canWrite (encodeStack state + a) 8 = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact writable 0 (by decide)
    · exact writable 8 (by decide)
    · exact writable 16 (by decide)
    · exact writable 24 (by decide)
    · exact writable 32 (by decide)
    · exact writable 40 (by decide)
  obtain ⟨trace, path, count, loaded, active, pc, link, observations⟩ :=
    encode_entry_prefix (ret := p.returnAddress) native.pc native.loaded native.status code native.stackAligned
      (encode_frame_aligned state native.stackAligned) readiness own
  obtain ⟨frameMem, lowered, _, arg0, arg1, arg2, arg3, a19, a20, a21, a22, _⟩ := encode_entry_facts state p.code.base
  have agree (r : Region) (apart : p.stack.Disjoint r) :
      RegionAgrees r (machineMemory state) (machineMemory after) := by
    intro addr inside
    change state.mem.read8 addr = after.mem.read8 addr
    rw [frameMem]
    apply Eq.symm
    apply encode_frame_outside
    intro i fits same
    apply apart addr
    refine ⟨?_, inside⟩
    rw [same, stack]
    exact caller_region_contains_offset p.stack validStack i (by omega)
  have pairwise : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := sep.1
  have nested := encode_measure_entry entry pc loaded active link arg0 arg1 arg2
    (agree items (sep.2 p.stack (by simp) items (by simp [Call.inputs])))
    (agree data (sep.2 p.stack (by simp) data (by simp [Call.inputs])))
    (agree scratch ((List.pairwise_cons.mp pairwise).1 scratch (by simp)))
    (fun a read => by rw [frameMem]; exact encode_frame_readable _ _ _ _ _ _ _ _ _ _ read)
    (fun a write => by rw [frameMem, encode_frame_writable]; exact write)
  refine ⟨trace, path, count, nested, ?_, ?_, ?_, ?_, lowered.trans stack, ?_, ?_⟩
  · exact a19.trans (native.arguments ⟨0, by change 0 < 4; decide⟩)
  · exact a20.trans (native.arguments ⟨1, by change 1 < 4; decide⟩)
  · exact a21.trans (native.arguments ⟨2, by change 2 < 4; decide⟩)
  · exact a22.trans (native.arguments ⟨3, by change 3 < 4; decide⟩)
  · exact agree output ((List.pairwise_cons.mp pairwise).1 output (by simp))
  · simpa only [stack] using observations

end Rlp.ARM64
