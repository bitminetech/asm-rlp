import RlpProofs.ARM64.EncodeOneRecord
import RlpProofs.ARM64.EncodeExitGate

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

def encodeForwardEvents (base sp : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) : List Rlp.Baseline.Event :=
  (((List.range' 0 records.size).flatMap
    (encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records bytes)) ++
      [measureEvent (base+0x3f8#64) sp, measureEvent (base+0x3fc#64) sp]) ++
      EncodeExitGate.success.events base sp

set_option maxRecDepth 16384 in
/-- From the real loop cursor with the published headers and measured
subtree lengths, emit the exact portable RLP byte list and reach the
wrapper epilogue with success status. -/
theorem encode_emit_all {P : Addr → Prop} {base ret : Addr} {items data scratch out : Region}
    {itemsOffset dataOffset : Nat} {records : Array Record} {bytes : ByteArray} {before s : Arm64.State}
    (entry : EncodeRecordCursor base items data scratch out itemsOffset dataOffset records bytes before s 0)
    (wf : WellFormed records bytes)
    (enoughScratch : scratchSize records.size ≤ scratch.bytes)
    (rootFits : 24 + subtreeLength records bytes 0 < wordLimit)
    (enoughOutput : 24 + subtreeLength records bytes 0 ≤ out.bytes)
    (header : Sized (machineMemory before) out)
    (offset : WordAt (machineMemory before) out.base 8 24)
    (length : WordAt (machineMemory before) out.base 16 (subtreeLength records bytes 0))
    (validScratch : scratch.Valid) (code : CodeProtected P base)
    (itemsApart : out.Disjoint items) (dataApart : out.Disjoint data) (scratchApart : out.Disjoint scratch)
    (itemsGrant : ∀ a, items.Contains a → P a) (dataGrant : ∀ a, data.Contains a → P a)
    (scratchGrant : ∀ a, scratch.Contains a → P a) (outGrant : ∀ a, out.Contains a → P a) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤
      4 + ((List.range' 0 records.size).map (encodeRecordCost records)).sum ∧
      after.pc = base+0x518#64 ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧ after.readReg64 .x0 = 0#64 ∧
      (Call.encode items data scratch out itemsOffset dataOffset records bytes).resultAt
        (machineMemory after) (after.readReg64 .x0).toNat ∧
      after.sp = before.sp ∧ after.vregs = before.vregs ∧ nonvolatile after = nonvolatile before ∧
      (∀ a, (∀ lane < subtreeLength records bytes 0, a ≠ out.base+BitVec.ofNat 64 (24+lane)) →
        after.mem.read8 a = before.mem.read8 a) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeForwardEvents base before.sp items data scratch out itemsOffset dataOffset records bytes := by
  obtain ⟨_, rootSize⟩ := encode_stream wf scratch.bytes out.bytes enoughScratch rootFits enoughOutput
  have room : 24+(wireSpan (wirePiece records bytes) 0 records.size).size ≤ out.bytes := by rwa [rootSize]
  obtain ⟨endLoop, body, emitted, steps, done, live, loaded, output, stack, vectors, preserved, readable, traversalEvents⟩ :=
    encode_traverse (ret := ret) entry code (encodeRecordCost records)
      (encodeRecordEvents base before.sp items data scratch out itemsOffset dataOffset records bytes)
      (fun j inRange _ cursor => by
        obtain ⟨next, events, run, bound, advanced, permissions, observations⟩ :=
          encode_one_record wf inRange cursor code header.1 header.2.2.2.1 validScratch enoughScratch room
            itemsApart dataApart scratchApart itemsGrant dataGrant scratchGrant outGrant
        exact ⟨next,events,run,bound,advanced,permissions,by simpa only [cursor.stack] using observations⟩)
  obtain ⟨wire, result, whole⟩ := output.completed wf enoughScratch rootFits enoughOutput header offset length
  obtain ⟨tail, publish, tailCount, status, memory, active, epilogue, exitEvents⟩ :=
    EncodeExitGate.success.retire (ret := ret) done loaded live code
  let after := (endLoop.writeReg64 .x0 (BitVec.ofNat 64 Status.ok.code)).setPC (base+0x518#64)
  have finalMem : after.mem = endLoop.mem := memory
  have mapped : (program base).CodeLoaded after.mem := finalMem.symm ▸ loaded
  have ok : after.readReg64 .x0 = 0#64 := status
  have exact : (Call.encode items data scratch out itemsOffset dataOffset records bytes).resultAt
      (machineMemory after) (after.readReg64 .x0).toNat := by
    rw [Call.resultAt, result, ok]
    exact ⟨rfl, by
      rw [show machineMemory after = machineMemory endLoop from congrArg Arm64.Memory.read8 memory]
      exact whole⟩
  have onlySet (q : Arm64.State) (val pc : Addr) :
      let next := (q.writeReg64 .x0 val).setPC pc
      next.sp = q.sp ∧ next.vregs = q.vregs ∧ nonvolatile next = nonvolatile q := by
    refine ⟨rfl, rfl, ?_⟩
    have one : nonvolatile ((q.writeReg64 .x0 val).setPC pc) = nonvolatile (q.writeReg64 .x0 val) := rfl
    exact one.trans (nv_write_gpr _ 0 _ (by decide))
  obtain ⟨sp, simd, nv⟩ := onlySet endLoop (BitVec.ofNat 64 Status.ok.code) (base+0x518#64)
  refine ⟨after, _, emitted.append publish, ?_, epilogue, active, mapped, ok, exact, sp.trans stack,
    simd.trans vectors, nv.trans preserved, ?_, ?_, ?_⟩
  · simp only [List.length_append, tailCount, Nat.sub_zero] at *
    omega
  · intro a outside
    rw [finalMem]
    apply output.retained
    intro lane fits
    exact outside lane (by rwa [rootSize] at fits)
  · intro a n read
    rw [finalMem]
    exact readable a n read
  · simp only [encodeForwardEvents, traversalEvents, exitEvents, stack, Nat.sub_zero]

end Rlp.ARM64
