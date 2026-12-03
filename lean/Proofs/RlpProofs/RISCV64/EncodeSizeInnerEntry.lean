import RlpProofs.RISCV64.EncodeSizeWrapper
import RlpProofs.RISCV64.EncodeSizeStack
import RlpProofs.RISCV64.MeasureNested
import RlpProofs.RISCV64.EncodeSizeTail
import RlpProofs.LayoutTransport

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

def encodeSizeContinuation (base : Addr) : Addr := Routine.encodeSize.address base + 0x10#64

theorem encode_size_continuation_outside_measure (base : Addr) {off : Nat}
    (fits : off < byteLength Routine.measure.instructions + 2) :
    encodeSizeContinuation base ≠ Routine.measure.address base + BitVec.ofNat 64 off := by
  intro equality
  have length : byteLength Routine.measure.instructions + 2 ≤ 208 := by decide +kernel
  change base + BitVec.ofNat 64 encodeSizeOffset + 16#64 = base + BitVec.ofNat 64 measureOffset + BitVec.ofNat 64 off at equality
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at equality
  have offsets := congrArg (fun a => (a - base).toNat) equality
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at offsets
  have high : measureOffset + off < 2^64 := by unfold measureOffset; omega
  rw [Nat.mod_eq_of_lt high] at offsets
  have relation : (encodeSizeOffset + 16) % 2^64 = 688 := by decide
  rw [relation] at offsets
  unfold measureOffset at offsets
  omega

theorem encode_size_stack_base {c : Call} {p : Placement} {auth : Authority} {s : State}
    (entry : Entry c p auth s) (size : p.stack.bytes = 32) :
    s.cpu.reg 2#5 - 32#64 = p.stack.base ∧ p.stack.base.toNat % 8 = 0 := by
  have source : s.cpu.reg 2#5 = p.stack.base + 32#64 := by rw [entry.sp, size]; rfl
  refine ⟨by rw [source, BitVec.add_comm p.stack.base, BitVec.add_sub_cancel], ?_⟩
  have aligned := entry.stackAligned
  rw [source, BitVec.toNat_add] at aligned
  change ((p.stack.base.toNat + 32) % (2^64)) % 16 = 0 at aligned
  omega

theorem encode_size_nested_entry {p : Placement} {auth : Authority} {state : State}
    {items data scratch out : Region} {ioff doff : Nat} {rs : Array Record} {bytes : ByteArray}
    (valid : (Call.encodeSize items data scratch out ioff doff rs bytes).valid state.cpu.mem.read8)
    (place : p.valid (.encodeSize items data scratch out ioff doff rs bytes) auth)
    (entry : Entry (.encodeSize items data scratch out ioff doff rs bytes) p auth state)
    (stackBytes : p.stack.bytes = 32) :
    let start := runEncodeSizePrologue state.cpu
    MeasureCallEntry p (encodeSizeContinuation p.code.base) items data scratch start ∧
      (Call.measure items data scratch ioff doff rs bytes).valid start.mem.read8 ∧
      start.reg 2#5 = p.stack.base ∧ start.reg 9#5 = scratch.base ∧ start.reg 18#5 = out.base ∧
      (∀ a, ¬p.stack.Contains a → start.mem.cells a = state.cpu.mem.cells a) ∧
      start.mem.read64 p.stack.base = state.cpu.reg 1#5 ∧
      start.mem.read64 (p.stack.base + 8#64) = state.cpu.reg 9#5 ∧
      start.mem.read64 (p.stack.base + 16#64) = state.cpu.reg 18#5 := by
  let c := Call.encodeSize items data scratch out ioff doff rs bytes
  let start := runEncodeSizePrologue state.cpu
  have machinePC : state.cpu.pc = Routine.encodeSize.address p.code.base := entry.pc
  obtain ⟨pc, link, sp, s1, s2, retained, stores⟩ := encode_size_prologue state.cpu machinePC
  obtain ⟨frameBase, frameAligned⟩ := encode_size_stack_base entry stackBytes
  have arg0 : state.cpu.reg 10#5 = items.base := entry.registers ⟨0, by change 0 < 4; decide⟩
  have arg1 : state.cpu.reg 11#5 = data.base := entry.registers ⟨1, by change 1 < 4; decide⟩
  have arg2 : state.cpu.reg 12#5 = scratch.base := entry.registers ⟨2, by change 2 < 4; decide⟩
  have arg3 : state.cpu.reg 13#5 = out.base := entry.registers ⟨3, by change 3 < 4; decide⟩
  have mem : start.mem = ((state.cpu.mem.write64 p.stack.base (state.cpu.reg 1#5)).write64
      (p.stack.base + 8#64) (state.cpu.reg 9#5)).write64 (p.stack.base + 16#64) (state.cpu.reg 18#5) := by
    change (runEncodeSizePrologue state.cpu).mem = _
    simpa only [frameBase] using stores
  have outside (a : Addr) (notStack : ¬p.stack.Contains a) :
      start.mem.cells a = state.cpu.mem.cells a := by
    rw [mem]
    exact store_prefix_framed state.cpu place.2.1 stackBytes a notStack
  have separation := place.2.2.2.2.2.1
  have stackItem : p.stack.Disjoint items := separation.2 p.stack List.mem_cons_self items (by simp [c, Call.inputs])
  have stackData : p.stack.Disjoint data := separation.2 p.stack List.mem_cons_self data (by simp [c, Call.inputs])
  have stackScratch : p.stack.Disjoint scratch := (List.pairwise_cons.mp separation.1).1 scratch (by simp [c, Call.mutableRegions])
  have scratchItem : scratch.Disjoint items :=
    separation.2 scratch (by simp [c, Call.mutableRegions]) items (by simp [c, Call.inputs])
  have scratchData : scratch.Disjoint data :=
    separation.2 scratch (by simp [c, Call.mutableRegions]) data (by simp [c, Call.inputs])
  have agreement {r : Region} (apart : p.stack.Disjoint r) :
      RegionAgrees r state.cpu.mem.read8 start.mem.read8 :=
    fun a inside => read8_of_cell a (outside a (fun stack => apart a ⟨stack,inside⟩)).symm
  obtain ⟨⟨itemsAt, dataAt, wf, scratchAt⟩, _⟩ := valid
  have nestedLayout : (Call.measure items data scratch ioff doff rs bytes).valid start.mem.read8 :=
    ⟨itemsAt.transport (agreement stackItem), dataAt.transport (agreement stackData), wf,
      scratchAt.transport (agreement stackScratch)⟩
  have continued : start.reg 1#5 = encodeSizeContinuation p.code.base := link.trans (by rw [machinePC]; rfl)
  have even : (encodeSizeContinuation p.code.base).toNat % 2 = 0 := by
    unfold encodeSizeContinuation Routine.address Routine.offset
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have entryAligned := entry.baseAligned
    unfold encodeSizeOffset
    simp only [BitVec.toNat_ofNat, Nat.reduceMod] at *
    omega
  refine ⟨⟨(retained 10#5 (by decide)).trans arg0, (retained 11#5 (by decide)).trans arg1,
    (retained 12#5 (by decide)).trans arg2, pc, continued, even, scratchItem, scratchData⟩,
    nestedLayout, sp.trans frameBase, s1.trans arg2, s2.trans arg3, outside, ?_⟩
  rw [mem]
  exact saved_stack_words state.cpu p.stack.base

#print axioms encode_size_nested_entry

end Rlp.RISCV64
