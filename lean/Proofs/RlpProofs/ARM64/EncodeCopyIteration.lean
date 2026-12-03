import RlpProofs.ARM64.EncodeCopyEvents
import RlpProofs.ARM64.EncodeCopyRange

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)

structure CopyLoan (P : Addr → Prop) (src dst : Region)
    (sourceOffset destOffset remaining : Nat) (s : Arm64.State) : Prop where
  validSource : src.Valid
  validDestination : dst.Valid
  separate : dst.Disjoint src
  sourceRoom : sourceOffset + remaining ≤ src.bytes
  destRoom : destOffset + remaining ≤ dst.bytes
  countFits : remaining < 2^64
  sourceArg : s.readReg64 .x3 = src.base + BitVec.ofNat 64 sourceOffset
  destArg : s.readReg64 .x11 = dst.base + BitVec.ofNat 64 destOffset
  counter : s.readReg64 .x4 = BitVec.ofNat 64 remaining
  readable : ∀ lane, lane < remaining →
    s.mem.canRead (src.base + BitVec.ofNat 64 (sourceOffset+lane)) 1 = true
  writable : ∀ a, dst.Contains a → s.mem.canWrite a 1 = true
  sourceLoan : ∀ a, src.Contains a → P a
  destLoan : ∀ a, dst.Contains a → P a

set_option maxRecDepth 4096 in
/-- A complete loop body copies its selected counter width, updates the
forward source and destination cursors, and retires the actual back edge. -/
theorem EncodeCopyWidth.copy_iteration (kind : EncodeCopyWidth)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {src dst : Region}
    {sourceOffset destOffset remaining : Nat}
    (loans : CopyLoan P src dst sourceOffset destOffset remaining s)
    (eligible : kind.size.bytes ≤ remaining)
    (pc : s.pc = base + BitVec.ofNat 64 kind.offset)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base) :
    let k := kind.size.bytes
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 4 ∧
      after.pc = base + BitVec.ofNat 64 kind.loopHead ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧
      CopyLoan P src dst (sourceOffset + k) (destOffset + k) (remaining - k) after ∧
      CopyRange s.mem after.mem (s.readReg64 .x3) (s.readReg64 .x11) k ∧
      nonvolatile after = nonvolatile s ∧ after.sp = s.sp ∧ after.vregs = s.vregs ∧ CopyKeepsLoop s after ∧
      (∀ addr n, after.mem.canWrite addr n = s.mem.canWrite addr n) ∧
      (∀ addr n, s.mem.canRead addr n = true → after.mem.canRead addr n = true) ∧
      trace = kind.events base s.sp (s.readReg64 .x3) (s.readReg64 .x11) := by
  let k := kind.size.bytes
  have rawSource : s.mem.canRead (s.readReg64 .x3) k = true := by
    rw [loans.sourceArg]
    apply caller_read_of_bytes
    intro lane bound
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using loans.readable lane (by omega)
  have rawDest : s.mem.canWrite (s.readReg64 .x11) k = true := by
    rw [loans.destArg]
    exact caller_region_write _ dst loans.validDestination loans.writable destOffset k (by
      have := loans.destRoom
      omega)
  have sourceGrant (lane : Nat) (fits : lane < k) : P (s.readReg64 .x3 + BitVec.ofNat 64 lane) := by
    rw [loans.sourceArg, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loans.sourceLoan _ (caller_region_contains_offset src loans.validSource _ (by
      have := loans.sourceRoom
      omega))
  have destinationGrant (lane : Nat) (fits : lane < k) : P (s.readReg64 .x11 + BitVec.ofNat 64 lane) := by
    rw [loans.destArg, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loans.destLoan _ (caller_region_contains_offset dst loans.validDestination _ (by
      have := loans.destRoom
      omega))
  let pair := kind.stored (kind.loaded s)
  obtain ⟨transfer, firstPath, pairCount, next, loaded, pairEvents⟩ :=
    kind.retire_pair (ret := ret) pc mapped live code rawSource rawDest sourceGrant destinationGrant
  obtain ⟨pairSP, pairLive, pairVectors, pairSource, pairCountReg, pairDest, pairNV, pairMem⟩ :=
    kind.pair_state s
  let reduced := pair.writeReg64 .x4 (pair.readReg64 .x4 - kind.counterDelta.zeroExtend 64)
  let after := reduced.setPC (base + BitVec.ofNat 64 kind.loopHead)
  have back := kind.repeat_pair (ret := ret) next loaded (pairLive.trans live) code
  have result : after.mem = s.mem.writeSized kind.size (s.readReg64 .x11)
      (s.mem.readSized kind.size false (s.readReg64 .x3)) := by
    exact pairMem
  have sourceNext : after.readReg64 .x3 = src.base + BitVec.ofNat 64 (sourceOffset + k) := by
    have same : after.readReg64 .x3 = pair.readReg64 .x3 := by
      change reduced.readReg64 .x3 = _
      simp [reduced, Arm64.Reg.x3, Arm64.Reg.x4]
    change pair.readReg64 .x3 = _ at pairSource
    rw [same, pairSource, loans.sourceArg, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have destNext : after.readReg64 .x11 = dst.base + BitVec.ofNat 64 (destOffset + k) := by
    have same : after.readReg64 .x11 = pair.readReg64 .x11 := by
      change reduced.readReg64 .x11 = _
      simp [reduced, Arm64.Reg.x11, Arm64.Reg.x4]
    change pair.readReg64 .x11 = _ at pairDest
    rw [same, pairDest, loans.destArg, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have countNext : after.readReg64 .x4 = BitVec.ofNat 64 (remaining - k) := by
    change reduced.readReg64 .x4 = _
    have imm : kind.counterDelta.zeroExtend 64 = BitVec.ofNat 64 k := by cases kind <;> rfl
    have value : reduced.readReg64 .x4 = pair.readReg64 .x4 - kind.counterDelta.zeroExtend 64 := by
      simp [reduced, Arm64.Reg.x4]
    change pair.readReg64 .x4 = _ at pairCountReg
    rw [value, pairCountReg, loans.counter, imm, BitVec.ofNat_sub_ofNat_of_le _ _ (by have := loans.countFits; omega) eligible]
  have keep : CopyLoan P src dst (sourceOffset + k) (destOffset + k) (remaining - k) after := by
    refine ⟨loans.validSource, loans.validDestination, loans.separate, ?_, ?_, by have := loans.countFits; omega,
      sourceNext, destNext, countNext, ?_, ?_, loans.sourceLoan, loans.destLoan⟩
    · have := loans.sourceRoom
      omega
    · have := loans.destRoom
      omega
    · intro a h
      rw [result]
      exact kind.copy_read_permissions _ _ _ _ _ (by
        simpa only [Nat.add_assoc] using loans.readable (k+a) (by omega))
    · intro a h
      rw [result, kind.copy_write_permissions]
      exact loans.writable a h
  have saved : nonvolatile after = nonvolatile s := by
    have onlyPC : nonvolatile after = nonvolatile reduced := by
      funext i
      rfl
    exact onlyPC.trans ((nv_write_gpr pair 4 _ (by decide)).trans pairNV)
  refine ⟨after, _, firstPath.append back, by simp [pairCount], rfl, pairLive.trans live, loaded,
    keep, ?_, saved, pairSP, pairVectors, ?_, ?_, ?_, ?_⟩
  · rw [result]
    exact kind.copied_range _ _ _
  · exact (kind.pair_keeps_loop s).trans (copy_keeps_loop_counter pair _ _)
  · intro a n
    rw [result]
    exact kind.copy_write_permissions _ _ _ _ _
  · intro a n read
    rw [result]
    exact kind.copy_read_permissions _ _ _ _ _ read
  · rw [pairEvents, next, pairSP, pc]
    cases kind <;> simp [EncodeCopyWidth.events, encodeStoreEvent, EncodeCopyWidth.offset,
      EncodeCopyWidth.size, BitVec.add_assoc] <;> rfl

end Rlp.ARM64
