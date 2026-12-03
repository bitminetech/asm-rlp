import RlpProofs.ARM64.EncodeLengthInit
import RlpProofs.ARM64.EncodeLengthLoop
import RlpProofs.ARM64.EncodeByteDelta

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open EthLib.Serialization.Rlp EthLib.Base.ByteOrder

def EncodeLengthSite.prefixSite : EncodeLengthSite → EncodePrefixSite
  | .bytes => .longBytes
  | .list => .longList

def EncodeLengthSite.kind : EncodeLengthSite → PayloadKind
  | .bytes => .bytes
  | .list => .list

def EncodeLengthSite.longPrefixEvents (site : EncodeLengthSite) (base sp out : Addr) (payload : Nat) :
    List Rlp.Baseline.Event :=
  let pc := base+BitVec.ofNat 64 site.prefixSite.offset
  [measureEvent pc sp, encodeByteEvent (pc+4#64) sp out, measureEvent (pc+8#64) sp] ++
    site.digitEvents base sp (out+1#64) (BitVec.ofNat 64 payload) (byteLength payload)

set_option maxRecDepth 16384 in
/-- Both native long-header routes emit the canonical prefix and each
big-endian length digit. The bytes route reaches the payload copy loop,
while the list route reaches the next-record increment. -/
theorem EncodeLengthSite.long_prefix (site : EncodeLengthSite)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {payload : Nat}
    (long : 56 ≤ payload) (fits : payload < wordLimit)
    (width : s.readReg64 .x5 = BitVec.ofNat 64 (byteLength payload))
    (value : s.readReg64 (.gpr site.value) = BitVec.ofNat 64 payload)
    (pc : s.pc = base + BitVec.ofNat 64 site.prefixSite.offset)
    (mapped : (program base).CodeLoaded s.mem) (running : s.status = .Running) (code : CodeProtected P base)
    (write : ∀ i, i < 1 + byteLength payload → s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 i) 1 = true)
    (owned : ∀ i, i < 1 + byteLength payload → P (s.readReg64 .x11 + BitVec.ofNat 64 i)) :
    let count := byteLength payload
    let headerByte := UInt8.ofNat (site.kind.offset + 55 + count)
    let expected : ByteArray := ⟨#[headerByte]⟩ ++ bigEndian payload
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 3 + 4*count ∧
      after.pc = base + BitVec.ofNat 64 (site.head + 16) ∧
      after.status = .Running ∧ (program base).CodeLoaded after.mem ∧
      after.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (1+count) ∧
      ByteDelta s.mem after.mem (s.readReg64 .x11) expected ∧
      after.readReg64 .x3 = s.readReg64 .x3 ∧ after.readReg64 .x4 = s.readReg64 .x4 ∧
      (∀ a n, after.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      CopyKeepsLoop s after ∧
      trace = site.longPrefixEvents base s.sp (s.readReg64 .x11) payload := by
  let count := byteLength payload
  let headerByte := UInt8.ofNat (site.kind.offset + 55 + count)
  let addr := s.readReg64 .x11
  let raw := s.readReg64 (.gpr site.prefixSite.source) + site.prefixSite.bias.zeroExtend 64
  let formed := (s.writeReg64 (.gpr site.prefixSite.dest) raw).advancePC
  let stored := ((formed.setMem (s.mem.write8 addr (raw.truncate 8))).writeReg64 .x11 (addr + 1#64)).advancePC
  let initialized := (stored.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 (8*count))).advancePC
  have allowed : s.mem.canWrite addr 1 = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using write 0 (by omega)
  have grant : P addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owned 0 (by omega)
  obtain ⟨lead, prefixMapped, _⟩ := site.prefixSite.retire (ret := ret) pc mapped running code allowed grant
  have initPC : stored.pc = base + BitVec.ofNat 64 (site.head - 4) := by
    cases site <;>
      simp [stored, formed, Arm64.State.setMem, pc, EncodeLengthSite.prefixSite,
        EncodePrefixSite.offset, EncodeLengthSite.head, BitVec.add_assoc] <;> rfl
  have storedFacts (q : Arm64.State) (mem : Arm64.Memory) (cursor : Addr) :
      let t := ((q.setMem mem).writeReg64 .x11 cursor).advancePC
      t.mem = mem ∧ t.status = q.status ∧ t.readReg64 .x11 = cursor ∧
      (∀ i : BitVec 5, i ≠ 11#5 → t.readReg64 (.gpr i) = q.readReg64 (.gpr i)) := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change ((q.setMem mem).writeReg64 .x11 cursor).readReg64 .x11 = _
      simp [Arm64.Reg.x11]
    · intro i h
      change ((q.setMem mem).writeReg64 .x11 cursor).readReg64 (.gpr i) = _
      cases q
      by_cases z : i = 31#5
      · subst i
        rfl
      · simp [Arm64.Reg.x11, h, z]
  obtain ⟨changed, active, cursor, kept⟩ := storedFacts formed (s.mem.write8 addr (raw.truncate 8)) (addr + 1#64)
  have formedWidth : formed.readReg64 (.gpr 5) = s.readReg64 .x5 := by
    cases site <;> simp [formed, EncodeLengthSite.prefixSite, EncodePrefixSite.dest, Arm64.Reg.x5]
  have keptWidth : stored.readReg64 .x5 = BitVec.ofNat 64 count :=
    (kept 5 (by decide)).trans (formedWidth.trans width)
  have formedValue : formed.readReg64 (.gpr site.value) = s.readReg64 (.gpr site.value) := by
    cases site <;> simp [formed, EncodeLengthSite.prefixSite, EncodePrefixSite.dest, EncodeLengthSite.value]
  have keptValue : stored.readReg64 (.gpr site.value) = BitVec.ofNat 64 payload :=
    (kept site.value (by cases site <;> decide)).trans (formedValue.trans value)
  obtain ⟨init, digitPC, countSet⟩ := site.init_counter (ret := ret) initPC prefixMapped
    (active.trans running) code keptWidth
  have digitValue : initialized.readReg64 (.gpr site.value) = BitVec.ofNat 64 payload := by
    cases site <;> simpa [initialized, EncodeLengthSite.counter, EncodeLengthSite.value] using keptValue
  have startDigits : initialized.readReg64 .x11 = addr + 1#64 := by
    change (stored.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 (8*count))).readReg64 .x11 = _
    have same : (stored.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 (8*count))).readReg64 .x11 =
        stored.readReg64 .x11 := by
      cases site <;> simp [EncodeLengthSite.counter, Arm64.Reg.x11]
    exact same.trans cursor
  have canDigit (i : Nat) (hi : i < count) :
      initialized.mem.canWrite (initialized.readReg64 .x11 + BitVec.ofNat 64 i) 1 = true := by
    have mem : initialized.mem = stored.mem := rfl
    rw [startDigits, mem, changed]
    change (s.mem.writeSized .B8 addr raw).canWrite _ 1 = true
    rw [canWrite_writeSized, BitVec.add_assoc,
      show (1#64 + BitVec.ofNat 64 i) = BitVec.ofNat 64 (1+i) by rw [BitVec.ofNat_add]]
    exact write (1+i) (by omega)
  have ownDigit (i : Nat) (hi : i < count) :
      P (initialized.readReg64 .x11 + BitVec.ofNat 64 i) := by
    rw [startDigits, BitVec.add_assoc,
      show (1#64 + BitVec.ofNat 64 i) = BitVec.ofNat 64 (1+i) by rw [BitVec.ofNat_add]]
    exact owned (1+i) (by omega)
  have positive : 0 < count := byteLength_pos (by omega)
  have bounded : count ≤ 8 := byteLength_le_of_lt (show payload < 256^8 from fits)
  obtain ⟨after, trail, digits, digitSize, atEnd, liveEnd, mapEnd, endCursor, endValue, endStack,
    endSIMD, endRegs, exactDigit, untouched, sourceAfter, countAfter, writableAfter, readableAfter, preservesLoop, observations⟩ :=
    site.emit_digits (s := initialized) (ret := ret) positive bounded countSet digitPC prefixMapped
      (active.trans running) code canDigit ownDigit
  have byte : raw.truncate 8 = headerByte.toBitVec := by
    have widthReg : s.readReg64 (.gpr site.prefixSite.source) = BitVec.ofNat 64 count := by
      cases site <;> exact width
    change (s.readReg64 (.gpr site.prefixSite.source) + site.prefixSite.bias.zeroExtend 64).truncate 8 = _
    rw [widthReg]
    cases site <;> apply BitVec.eq_of_toNat_eq <;>
      simp [headerByte, EncodeLengthSite.prefixSite, EncodePrefixSite.bias, EncodeLengthSite.kind,
        PayloadKind.offset, BitVec.toNat_add, Nat.mod_eq_of_lt (show count < 2^64 by omega),
        Nat.mod_eq_of_lt (show count + 183 < 2^64 by omega),
        Nat.mod_eq_of_lt (show count + 247 < 2^64 by omega), BitVec.truncate_eq_setWidth,
        UInt8.toBitVec, UInt8.ofNat, Nat.add_comm]
  have firstByte : ByteDelta s.mem initialized.mem addr ⟨#[headerByte]⟩ := by
    have same : initialized.mem = stored.mem := rfl
    rw [same, changed, byte]
    exact ByteDelta.byte _ _ _
  have sizeEq : (bigEndian payload).size = count := by simp [bigEndian, ByteArray.size, count]
  have suffixBytes : ByteDelta initialized.mem after.mem (addr + 1#64) (bigEndian payload) := by
    constructor
    · intro i
      have bound : i.val < count := by simpa only [sizeEq] using i.isLt
      have exact := exactDigit ⟨i.val, bound⟩
      have payloadNat : (initialized.readReg64 (.gpr site.value)).toNat = payload := by
        rw [digitValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show payload < 2^64 from fits)]
      rw [startDigits, payloadNat] at exact
      simpa only [Nat.zero_add] using exact
    · intro a excluded
      apply untouched a
      rw [startDigits]
      intro lane small
      exact excluded lane (by rwa [sizeEq])
  have result := firstByte.append suffixBytes (by rw [sizeEq]; change 1+count < 2^64; omega)
  have initialSource : initialized.readReg64 .x3 = s.readReg64 .x3 := by
    have keptAfterStore : stored.readReg64 .x3 = s.readReg64 .x3 := by
      refine (kept 3 (by decide)).trans ?_
      cases site <;> simp [formed, EncodeLengthSite.prefixSite, EncodePrefixSite.dest, Arm64.Reg.x3]
    have same : initialized.readReg64 .x3 = stored.readReg64 .x3 := by
      cases site <;> simp [initialized, EncodeLengthSite.counter, Arm64.Reg.x3]
    exact same.trans keptAfterStore
  have initialCount : initialized.readReg64 .x4 = s.readReg64 .x4 := by
    have keptAfterStore : stored.readReg64 .x4 = s.readReg64 .x4 := by
      refine (kept 4 (by decide)).trans ?_
      cases site <;> simp [formed, EncodeLengthSite.prefixSite, EncodePrefixSite.dest, Arm64.Reg.x4]
    have same : initialized.readReg64 .x4 = stored.readReg64 .x4 := by
      cases site <;> simp [initialized, EncodeLengthSite.counter, Arm64.Reg.x4]
    exact same.trans keptAfterStore
  have initialMemory : initialized.mem = s.mem.write8 addr (raw.truncate 8) := by
    have unchanged : initialized.mem = stored.mem := rfl
    exact unchanged.trans changed
  refine ⟨after, _, (lead.append init).append digits, by simp [digitSize]; omega,
    atEnd, liveEnd, mapEnd, ?_, result, sourceAfter.trans initialSource, countAfter.trans initialCount, ?_, ?_, ?_, ?_⟩
  · rw [endCursor, startDigits, BitVec.ofNat_add, BitVec.add_assoc]
  · intro a n
    rw [writableAfter, initialMemory]
    exact canWrite_writeSized s.mem .B8 addr raw a n
  · intro a n read
    apply readableAfter
    rw [initialMemory]
    exact canRead_write8 _ _ _ _ _ read
  · have r1 : CopyKeepsLoop s formed :=
      (copy_loop_write_kept s site.prefixSite.dest _ (by cases site <;> decide)).trans
        (copy_loop_advance_kept _)
    have r2 : CopyKeepsLoop formed stored :=
      ((copy_loop_mem_kept formed _).trans (copy_loop_write_kept _ 11 _ (by decide))).trans
        (copy_loop_advance_kept _)
    have r3 : CopyKeepsLoop stored initialized :=
      (copy_loop_write_kept stored site.counter _ (by cases site <;> decide)).trans
        (copy_loop_advance_kept _)
    exact ((r1.trans r2).trans r3).trans preservesLoop
  · have beforeInit : stored.sp = s.sp := by cases site <;> rfl
    have beforeDigits : initialized.sp = s.sp := by cases site <;> rfl
    rw [observations, beforeDigits, startDigits, digitValue, beforeInit, initPC, pc]
    cases site <;> simp [EncodeLengthSite.longPrefixEvents, BitVec.add_assoc, addr, count] <;>
      repeat' first | apply And.intro | rfl

end Rlp.ARM64
