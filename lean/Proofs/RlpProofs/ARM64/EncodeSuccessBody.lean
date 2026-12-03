import RlpProofs.ARM64.EncodeEmitAll
import RlpProofs.ARM64.EncodeAdmitted
import RlpProofs.ARM64.EncodeLoopSetup
import RlpProofs.LayoutTransport
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.ARM64.ImportedZeroPad

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

private theorem header_pair_outside (m : Arm64.Memory) (out a : Addr) (len : Nat)
    (outside : ∀ lane, 8 ≤ lane → lane < 24 → a ≠ out+BitVec.ofNat 64 lane) :
    (writePair m (out+8#64) 24#64 (BitVec.ofNat 64 len)).read8 a = m.read8 a := by
  change ((m.write64 (out+8#64) 24#64).write64 (out+8#64+8#64) (BitVec.ofNat 64 len)).read8 a = _
  rw [show out+8#64+8#64 = out+16#64 by rw [BitVec.add_assoc]; rfl]
  rw [read8_write64_outside_ne, read8_write64_outside_ne]
  · intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (8+i.val) (by omega) (by have := i.isLt; omega)
  · intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (16+i.val) (by omega) (by have := i.isLt; omega)

private theorem keep_out_size_word (m : Arm64.Memory) (out : Region) (len : Nat)
    (size : Sized m.read8 out) :
    Sized (writePair m (out.base+8#64) 24#64 (BitVec.ofNat 64 len)).read8 out := by
  refine ⟨size.1, size.2.1, size.2.2.1, size.2.2.2.1, fun lane => ?_⟩
  change (writePair m (out.base+8#64) 24#64 (BitVec.ofNat 64 len)).read8
    (out.base+BitVec.ofNat 64 (0+lane.val)) = _
  rw [header_pair_outside _ _ _ _ ?_]
  · exact size.2.2.2.2 lane
  · intro j lo hi eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj out.base).mp eq)
    have within := lane.isLt
    simp only [Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lane.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega)] at same
    omega

def encodeSuccessEvents (base sp : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) : List Rlp.Baseline.Event :=
  (encodeAdmissionEvents base sp scratch.base out.base ++ encodeSetupEvents base sp items.base data.base) ++
    encodeForwardEvents base sp items data scratch out itemsOffset dataOffset records bytes

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
/-- The admitted encoder retires its native guard/header/setup sequence and
every preorder record, producing the byte list specified by the public ABI. -/
theorem encode_success_body {P : Addr → Prop} {base ret : Addr} {items data scratch out : Region}
    {itemsOffset dataOffset : Nat} {records : Array Record} {bytes : ByteArray} {s : Arm64.State}
    (wf : WellFormed records bytes) (room : scratchSize records.size ≤ scratch.bytes)
    (fits : 24+subtreeLength records bytes 0 < wordLimit)
    (enough : 24+subtreeLength records bytes 0 ≤ out.bytes)
    (measured : ScratchSuffix s.mem scratch records bytes 0)
    (pc : s.pc = base+0x3b4#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) (ok : s.readReg64 .x0 = 0#64)
    (itemPtr : s.readReg64 .x19 = items.base) (dataPtr : s.readReg64 .x20 = data.base)
    (scratchPtr : s.readReg64 .x21 = scratch.base) (outPtr : s.readReg64 .x22 = out.base)
    (itemsAt : ItemsAt (machineMemory s) items itemsOffset records)
    (dataAt : ByteListAt (machineMemory s) data dataOffset bytes)
    (outSized : Sized (machineMemory s) out) (scratchValid : scratch.Valid)
    (apartItems : out.Disjoint items) (apartData : out.Disjoint data) (apartScratch : out.Disjoint scratch)
    (readItemsHeader : ∀ a, (Region.mk items.base 24).Contains a → s.mem.canRead a 1 = true)
    (readItems : ∀ a, (Region.mk (items.base+BitVec.ofNat 64 itemsOffset) (32*records.size)).Contains a → s.mem.canRead a 1 = true)
    (readDataHeader : ∀ a, (Region.mk data.base 24).Contains a → s.mem.canRead a 1 = true)
    (readData : ∀ a, (Region.mk (data.base+BitVec.ofNat 64 dataOffset) bytes.size).Contains a → s.mem.canRead a 1 = true)
    (readScratch : ∀ a, scratch.Contains a → s.mem.canRead a 1 = true)
    (readOut : ∀ a, (Region.mk out.base 8).Contains a → s.mem.canRead a 1 = true)
    (writeOut : ∀ a, out.Contains a → s.mem.canWrite a 1 = true)
    (ownItems : ∀ a, items.Contains a → P a) (ownData : ∀ a, data.Contains a → P a)
    (ownScratch : ∀ a, scratch.Contains a → P a) (ownOut : ∀ a, out.Contains a → P a) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤
      21 + ((List.range' 0 records.size).map (encodeRecordCost records)).sum ∧
      after.pc = base+0x518#64 ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧ after.readReg64 .x0 = 0#64 ∧
      (Call.encode items data scratch out itemsOffset dataOffset records bytes).resultAt
        (machineMemory after) (after.readReg64 .x0).toNat ∧
      after.sp = s.sp ∧ after.vregs = s.vregs ∧ nonvolatile after = nonvolatile s ∧
      (∀ a, (∀ lane, 8 ≤ lane → lane < 24+subtreeLength records bytes 0 → a ≠ out.base+BitVec.ofNat 64 lane) →
        after.mem.read8 a = s.mem.read8 a) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeSuccessEvents base s.sp items data scratch out itemsOffset dataOffset records bytes := by
  let root := subtreeLength records bytes 0
  have word : WordAt (machineMemory s) scratch.base 8 root := by
    simpa only [Nat.mul_zero,Nat.add_zero] using measured 0 (Nat.le_refl _) wf.nonempty
  have rootRead : s.mem.canRead (scratch.base+8#64) 8 = true :=
    caller_region_read _ scratch scratchValid readScratch 8 8 (by unfold scratchSize at room; have := wf.nonempty; omega)
  have rootOwn (i : Nat) (h : i < 8) : P (scratch.base+8#64+BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ownScratch _ (caller_region_contains_offset scratch scratchValid _ (by
      unfold scratchSize at room
      have := wf.nonempty
      omega))
  have headerValid : (Region.mk out.base 8).Valid := by
    have valid := outSized.1
    have width := outSized.2.2.1
    unfold Region.Valid at valid ⊢
    change out.base.toNat + 8 ≤ 2^64
    omega
  have ownHeader (i : Nat) (h : i < 8) : P (out.base+BitVec.ofNat 64 i) :=
    ownOut _ (caller_region_contains_offset out outSized.1 _ (by have := outSized.2.2.1; omega))
  have capRead : s.mem.canRead out.base 8 = true := by
    have read := caller_region_read s.mem ⟨out.base, 8⟩ headerValid readOut 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read
  have headerWrite (offset : Nat) (inside : offset+8 ≤ 24) :
      s.mem.canWrite (out.base+BitVec.ofNat 64 offset) 8 = true :=
    caller_region_write s.mem out outSized.1 writeOut offset 8 (by omega)
  obtain ⟨published, first, head, headCount, initPC, active, mapped, retained, headers, offset, length, originalStack, originalVectors, admissionEvents⟩ :=
    encode_admitted_prefix (ret := ret) pc loaded live code ok scratchPtr outPtr word (by omega) (by omega)
      outSized rootRead capRead (headerWrite 8 (by decide)) (headerWrite 16 (by decide)) rootOwn ownHeader
      (fun i _ h => ownOut _ (caller_region_contains_offset out outSized.1 i (by omega)))
  have unchanged (r : Region) (apart : out.Disjoint r) : RegionAgrees r (machineMemory s) (machineMemory published) := by
    intro a h
    change s.mem.read8 a = published.mem.read8 a
    rw [headers]
    symm
    apply header_pair_outside
    intro i _ small eq
    apply apart a
    refine ⟨?_, h⟩
    rw [eq]
    exact caller_region_contains_offset out outSized.1 i (by omega)
  have grantRead (a : Addr) (w : s.mem.canRead a 1 = true) : published.mem.canRead a 1 = true := by
    rw [headers]
    unfold writePair
    exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ w)
  have grantWrite (a : Addr) (w : s.mem.canWrite a 1 = true) : published.mem.canWrite a 1 = true := by
    rw [headers]
    simp only [writePair,canWrite_write64]
    exact w
  have nextWords : ScratchSuffix published.mem scratch records bytes 0 := by
    intro j start inside
    have prior := measured j start inside
    refine ⟨prior.1, fun lane => ?_⟩
    have inScratch : scratch.Contains (scratch.base+BitVec.ofNat 64 (8+8*j+lane.val)) :=
      caller_region_contains_offset scratch scratchValid _ (by
        unfold scratchSize at room
        have := lane.isLt
        omega)
    exact ((unchanged scratch apartScratch) _ inScratch).symm.trans (prior.2 lane)
  obtain ⟨start, prelude, setup, initCount, setupMem, cursor, setupEvents⟩ :=
    encode_loop_setup (ret := ret)
      ((congrFun retained ⟨1, by decide⟩).trans itemPtr) ((congrFun retained ⟨2, by decide⟩).trans dataPtr)
      ((congrFun retained ⟨3, by decide⟩).trans scratchPtr) ((congrFun retained ⟨4, by decide⟩).trans outPtr)
      (itemsAt.transport (unchanged items apartItems)) (dataAt.transport (unchanged data apartData)) nextWords initPC
      mapped active code
      (fun a h => grantRead a (readItemsHeader a h)) (fun a h => grantRead a (readItems a h))
      (fun a h => grantRead a (readDataHeader a h)) (fun a h => grantRead a (readData a h))
      (fun a h => grantRead a (readScratch a h)) (fun a h => grantWrite a (writeOut a h)) ownItems ownData
  have newSized : Sized (machineMemory published) out := by
    rw [show machineMemory published = _ from congrArg Arm64.Memory.read8 headers]
    exact keep_out_size_word s.mem out root outSized
  obtain ⟨after, body, emitted, count, done, returned, retainedCode, status, result, sp, vectors, regs, retainedOutside, readable, forwardEvents⟩ :=
    encode_emit_all (ret := ret) cursor wf room fits enough newSized offset length scratchValid code
      apartItems apartData apartScratch ownItems ownData ownScratch ownOut
  refine ⟨after, _, (head.append setup).append emitted, ?_, done, returned, retainedCode, status,
    result, sp.trans originalStack, vectors.trans originalVectors, regs.trans retained, ?_, ?_, ?_⟩
  · simp only [List.length_append, headCount, initCount]
    omega
  · intro a outside
    rw [retainedOutside a (fun lane h => outside (24+lane) (by omega) (by omega)), headers]
    apply header_pair_outside
    intro i low small
    exact outside i low (by omega)
  · intro a n allowed
    apply readable
    rw [setupMem, headers]
    unfold writePair
    exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ allowed)
  · rw [admissionEvents, setupEvents, forwardEvents, originalStack]
    rfl

end Rlp.ARM64
