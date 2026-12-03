import RlpProofs.RISCV64.MeasureEventModel

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Rlp.Baseline (Event)
open Rlp.Reference Rlp.Layout

def stripEvent (e : Event) : Event :=
  { e with fetched := [], sp := 0#64 }

def MeasureEventSite.atBase (base : Addr) (s : MeasureEventSite) : Event :=
  { pc := base + BitVec.ofNat 64 s.offset, fetched := [], reads := s.reads, writes := s.writes, sp := 0#64 }

def blockObservations (rows : List (CPU × Op)) : List Event :=
  rows.map fun row => stripEvent (observation row.2 row.1)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem measure_prelude_event_blocks (s : CPU) {base items data scratch : Addr}
    (pc : s.pc = Routine.measure.address base) (r0 : s.reg 10#5 = items)
    (r1 : s.reg 11#5 = data) (r2 : s.reg 12#5 = scratch) :
    blockObservations (positionRows s measurePrelude) =
      (measurePreludeEvents items data scratch).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
  simp [blockObservations, positionRows, measurePrelude, measurePreludeEvents, bareSites, readSite,
    MeasureEventSite.atBase, stripEvent, observation, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.bytes, CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc] at *
  grind

theorem measure_exit_event_blocks (exit : MeasureExit) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.measure.address base + BitVec.ofNat 64 exit.offset) :
    blockObservations (positionRows s [(0,exit.setStatus),(0,measureRet)]) =
      exit.eventSites.map (MeasureEventSite.atBase (Routine.measure.address base)) := by
  simp [blockObservations, positionRows, MeasureExit.eventSites, bareSites, MeasureEventSite.atBase,
    stripEvent, observation, MeasureExit.setStatus, measureRet, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, pc, BitVec.ofNat_add, BitVec.add_assoc]

local macro "simp_events" : tactic =>
  `(tactic|
    simp [blockObservations, positionRows, bareSites, readSite, writeSite, MeasureEventSite.atBase,
      stripEvent, observation, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.bytes, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc])

theorem measure_list_setup_event_blocks (s : CPU) {base row : Addr}
    (pc : s.pc = Routine.measure.address base + 0x6c#64) (recordBase : s.reg 17#5 = row) :
    blockObservations (positionRows s measureListSetup) =
      ([readSite 0x6c (row + 24#64)] ++ bareSites [0x70,0x72,0x76]).map
        (MeasureEventSite.atBase (Routine.measure.address base)) := by
  unfold measureListSetup
  simp_events
  simp [CPU.reg] at recordBase
  simp [pc, recordBase, CPU.reg, BitVec.add_assoc]

theorem measure_store_event_blocks (s : CPU) {base scratch : Addr} {i : Nat}
    (pc : s.pc = Routine.measure.address base + 0xb6#64)
    (index : s.reg 14#5 = BitVec.ofNat 64 i) (scratchBase : s.reg 16#5 = scratch + 8#64) :
    blockObservations (positionRows s measureStore) =
      (measureStoreEvents scratch i).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
  have addr : (s.reg 14#5 <<< 3) + s.reg 16#5 = cellAt scratch i := by
    rw [index, scratchBase, BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 8 + (scratch + BitVec.ofNat 64 8) = _
    rw [← BitVec.ofNat_mul, BitVec.add_comm _ (scratch + _), BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_comm i]
    rfl
  unfold measureStore measureStoreEvents
  simp_events
  simp [CPU.reg] at addr
  simp [pc, addr, CPU.reg, BitVec.add_assoc]

theorem measure_select_event_blocks (s : CPU) {base items : Addr} {i : Nat}
    (pc : s.pc = Routine.measure.address base + 0x1c#64)
    (pos : s.reg 14#5 = BitVec.ofNat 64 (i + 1)) (indexFits : i + 1 < 2^64)
    (itemBase : s.reg 13#5 = items) :
    blockObservations (positionRows s measureSelect) =
      (measureSelectEvents (items + BitVec.ofNat 64 (32 * i))).map
        (MeasureEventSite.atBase (Routine.measure.address base)) := by
  have nonzero : BitVec.ofNat 64 (i + 1) ≠ 0#64 := by
    intro equal
    have nat := congrArg BitVec.toNat equal
    change (i + 1) % 2^64 = 0 at nat
    rw [Nat.mod_eq_of_lt indexFits] at nat
    omega
  have dec : BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 = BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have addr : (BitVec.ofNat 64 i <<< 5) + items = items + BitVec.ofNat 64 (32 * i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 32 + items = _
    rw [BitVec.add_comm _ items, ← BitVec.ofNat_mul, Nat.mul_comm]
  have concretePos : s.regs[14] = BitVec.ofNat 64 (i + 1) := by simpa [CPU.reg] using pos
  have concreteBase : s.regs[13] = items := by simpa [CPU.reg] using itemBase
  unfold measureSelect measureSelectEvents measureOuterGuard
  simp_events
  simp only [Crypto.RISCV64.Branch.taken, CPU.reg, pc, concretePos, concreteBase, nonzero, if_false]
  simp [concretePos, concreteBase, pc, dec, addr, if_neg nonzero, BitVec.add_assoc]

theorem measure_leaf_multiple_event_blocks (s : CPU) {base row payload : Addr}
    {n : Nat} {low : Bool} (nonsingle : n ≠ 1)
    (pc : s.pc = Routine.measure.address base + 0x30#64) (recordBase : s.reg 17#5 = row) :
    blockObservations (positionRows s (measureLowLeaf.take 2)) =
      (measureLeafPrefixEvents row payload n low).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
  unfold measureLowLeaf measureLeafPrefixEvents
  rw [if_neg nonsingle]
  simp_events
  simp [CPU.reg] at recordBase
  simp [pc, recordBase, CPU.reg, BitVec.add_assoc]

theorem measure_leaf_single_event_blocks (s : CPU) {base row payload : Addr} {off : Nat}
    (pc : s.pc = Routine.measure.address base + 0x30#64) (recordBase : s.reg 17#5 = row)
    (dataAddr : s.reg 15#5 + BitVec.ofNat 64 off = payload) (one : s.reg 6#5 = 1#64)
    (length : WordAt s.mem.read8 (s.reg 17#5) 16 1)
    (offset : WordAt s.mem.read8 (s.reg 17#5) 8 off) :
    blockObservations (positionRows s (measureLowLeaf.take 7)) =
      (measureLeafPrefixEvents row payload 1 false).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
  have atLength := read_word_at length
  have atOffset := read_word_at offset
  simp only [BitVec.ofNat_eq_ofNat] at atLength atOffset
  have payloadAddr := dataAddr
  rw [BitVec.add_comm] at payloadAddr
  unfold measureLowLeaf measureLeafPrefixEvents
  simp only [if_pos rfl, if_false]
  simp_events
  simp [pc, atLength, atOffset, payloadAddr, one, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Branch.taken, BitVec.add_assoc]
  simp [CPU.reg] at recordBase dataAddr one atLength atOffset payloadAddr
  rw [recordBase] at atLength atOffset
  simp [pc, recordBase, atLength, atOffset, payloadAddr, one, CPU.reg,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, BitVec.add_assoc]

theorem measure_leaf_low_event_blocks (s : CPU) {base row payload : Addr} {off : Nat}
    {b : BitVec 8} (pc : s.pc = Routine.measure.address base + 0x30#64)
    (recordBase : s.reg 17#5 = row) (dataAddr : s.reg 15#5 + BitVec.ofNat 64 off = payload)
    (one : s.reg 6#5 = 1#64) (length : WordAt s.mem.read8 (s.reg 17#5) 16 1)
    (offset : WordAt s.mem.read8 (s.reg 17#5) 8 off) (byte : s.mem.read8 payload = b)
    (low : b.toNat < 128) :
    blockObservations (positionRows s measureLowLeaf) =
      (measureLeafPrefixEvents row payload 1 true).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
  have atLength := read_word_at length
  have atOffset := read_word_at offset
  simp only [BitVec.ofNat_eq_ofNat] at atLength atOffset
  have payloadAddr := dataAddr
  rw [BitVec.add_comm] at payloadAddr
  have below : (b.zeroExtend 64).ult 128#64 = true := by
    apply decide_eq_true
    change (b.setWidth 64).toNat < 128
    rwa [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  unfold measureLowLeaf measureLeafPrefixEvents
  simp only [if_pos rfl, if_true]
  simp_events
  simp [CPU.reg] at recordBase dataAddr one atLength atOffset payloadAddr
  rw [recordBase] at atLength atOffset
  simp [pc, recordBase, atLength, atOffset, payloadAddr, one, byte, below, CPU.reg,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, BitVec.add_assoc]

private theorem childSlot (scratch : Addr) (i : Nat) :
    (BitVec.ofNat 64 i <<< 3) + (scratch + 8#64) = cellAt scratch i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 i * BitVec.ofNat 64 8 + (scratch + BitVec.ofNat 64 8) = _
  rw [← BitVec.ofNat_mul, BitVec.add_comm _ (scratch + _), BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.mul_comm i]
  rfl

private theorem childSpanAddr (items : Addr) (i : Nat) :
    (BitVec.ofNat 64 i <<< 5) + items + 24#64 =
      items + BitVec.ofNat 64 (32 * i + 24) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 i * BitVec.ofNat 64 32 + items + BitVec.ofNat 64 24 = _
  rw [← BitVec.ofNat_mul, Nat.mul_comm i, BitVec.add_comm _ items, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem measure_child_prefix_event_blocks (s : CPU) {base scratch : Addr} {i stop : Nat}
    (pc : s.pc = Routine.measure.address base + 0x78#64)
    (table : s.reg 16#5 = scratch + 8#64)
    (cursor : s.reg 28#5 = BitVec.ofNat 64 i) (limit : s.reg 7#5 = BitVec.ofNat 64 stop)
    (beforeEnd : i < stop) (stopFits : stop < 2^64) :
    blockObservations (positionRows s (measureChild.take 6)) =
      (bareSites [0x78,0x7c,0x80] ++ [readSite 0x82 (cellAt scratch i)] ++ bareSites [0x86,0x88]).map
        (MeasureEventSite.atBase (Routine.measure.address base)) := by
  have lt : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 stop) = true := by
    apply decide_eq_true
    change i % (2^64) < stop % (2^64)
    rwa [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt stopFits]
  unfold measureChild measureChildGuard
  simp_events
  simp [CPU.reg] at cursor limit table
  simp [pc, cursor, limit, table, lt, childSlot, CPU.reg, Crypto.RISCV64.Branch.taken, BitVec.add_assoc]

theorem measure_child_full_event_blocks (s : CPU) {base scratch items : Addr}
    {i stop acc bytesLen : Nat}
    (pc : s.pc = Routine.measure.address base + 0x78#64)
    (table : s.reg 16#5 = scratch + 8#64) (itemBase : s.reg 13#5 = items)
    (cursor : s.reg 28#5 = BitVec.ofNat 64 i) (limit : s.reg 7#5 = BitVec.ofNat 64 stop)
    (sum : s.reg 30#5 = BitVec.ofNat 64 acc) (beforeEnd : i < stop) (stopFits : stop < 2^64)
    (length : WordAt s.mem.read8 scratch (8 + 8 * i) bytesLen)
    (fits : acc + bytesLen < 2^64) :
    blockObservations (positionRows s measureChild) =
      (bareSites [0x78,0x7c,0x80] ++ [readSite 0x82 (cellAt scratch i)] ++ bareSites [0x86,0x88] ++
        bareSites [0x8c,0x90] ++ [readSite 0x92 (items + BitVec.ofNat 64 (32 * i + 24))] ++
          bareSites [0x96,0x98]).map (MeasureEventSite.atBase (Routine.measure.address base)) := by
  have lt : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 stop) = true := by
    apply decide_eq_true
    change i % (2^64) < stop % (2^64)
    rwa [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt stopFits]
  have noCarry : (BitVec.ofNat 64 (acc + bytesLen)).ult (BitVec.ofNat 64 bytesLen) = false := by
    apply decide_eq_false
    change ¬ ((acc + bytesLen) % (2^64) < bytesLen % (2^64))
    rw [Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (show bytesLen < 2^64 from length.1)]
    omega
  have lenRead := read_word_at length
  unfold measureChild measureChildGuard
  simp_events
  simp [CPU.reg] at cursor limit table itemBase sum
  simp [pc, cursor, limit, table, itemBase, sum, lt, noCarry, childSlot, childSpanAddr,
    cellAt, lenRead, CPU.reg, Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [← BitVec.add_assoc, childSpanAddr]


#print axioms measure_prelude_event_blocks
#print axioms measure_exit_event_blocks

end Rlp.RISCV64
