import RlpProofs.RISCV64.EncodeFrameMemory
import RlpProofs.RISCV64.MeasureNested
import RlpProofs.LayoutTransport

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

def encodeContinuation (base : Addr) : Addr := Routine.encode.address base + 0x18#64

theorem encode_continuation_not_measure (base : Addr) {off : Nat}
    (within : off < byteLength Routine.measure.instructions + 2) :
    encodeContinuation base ≠ Routine.measure.address base + BitVec.ofNat 64 off := by
  intro equal
  have measureSize : byteLength Routine.measure.instructions + 2 ≤ 208 := by decide +kernel
  change base + BitVec.ofNat 64 encodeOffset + 24#64 = base + BitVec.ofNat 64 measureOffset + BitVec.ofNat 64 off at equal
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
  have relative := congrArg (fun a => (a - base).toNat) equal
  change (base + BitVec.ofNat 64 (encodeOffset + 24) - base).toNat =
    (base + BitVec.ofNat 64 (measureOffset + off) - base).toNat at relative
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at relative
  have small : measureOffset + off < 2^64 := by unfold measureOffset; omega
  rw [Nat.mod_eq_of_lt small] at relative
  have endOffset : (encodeOffset + 24) % 2^64 = 744 := by decide
  rw [endOffset] at relative
  unfold measureOffset at relative
  omega

theorem encode_frame_base {c : Call} {p : Placement} {auth : Authority} {state : State}
    (entry : Entry c p auth state) (stackSize : p.stack.bytes = 48) :
    state.cpu.reg 2#5 - 48#64 = p.stack.base ∧ p.stack.base.toNat % 8 = 0 := by
  have eq : state.cpu.reg 2#5 = p.stack.base + 48#64 := by rw [entry.sp, stackSize]
  refine ⟨by rw [eq, BitVec.add_sub_cancel], ?_⟩
  have aligned := entry.stackAligned
  rw [eq, BitVec.toNat_add] at aligned
  change ((p.stack.base.toNat + 48) % (2^64)) % 16 = 0 at aligned
  omega

theorem encode_nested_entry {p : Placement} {auth : Authority} {s : State}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (valid : (Call.encode items data scratch out io bo rs bytes).valid s.cpu.mem.read8)
    (place : p.valid (.encode items data scratch out io bo rs bytes) auth)
    (entry : Entry (.encode items data scratch out io bo rs bytes) p auth s)
    (stackSize : p.stack.bytes = 48) :
    let start := applySites s.cpu encodeFrameEnter
    MeasureCallEntry p (encodeContinuation p.code.base) items data scratch start ∧
      (Call.measure items data scratch io bo rs bytes).valid start.mem.read8 ∧
      Sized start.mem.read8 out ∧
      start.reg 2#5 = p.stack.base ∧ start.reg 9#5 = items.base ∧ start.reg 18#5 = data.base ∧
      start.reg 19#5 = scratch.base ∧ start.reg 20#5 = out.base ∧
      (∀ a, ¬p.stack.Contains a → start.mem.cells a = s.cpu.mem.cells a) ∧
      (∀ slot ∈ encodeSavedSlots, start.mem.read64 (p.stack.base + slot.2) = s.cpu.reg slot.1) := by
  let c := Call.encode items data scratch out io bo rs bytes
  let start := applySites s.cpu encodeFrameEnter
  have enterPC : s.cpu.pc = Routine.encode.address p.code.base := entry.pc
  obtain ⟨targetPC, mem, regs⟩ := encode_frame_enter_effect s.cpu enterPC
  obtain ⟨baseFrame, alignFrame⟩ := encode_frame_base entry stackSize
  have a0 : s.cpu.reg 10#5 = items.base := entry.registers ⟨0, by change 0 < 4; decide⟩
  have a1 : s.cpu.reg 11#5 = data.base := entry.registers ⟨1, by change 1 < 4; decide⟩
  have a2 : s.cpu.reg 12#5 = scratch.base := entry.registers ⟨2, by change 2 < 4; decide⟩
  have a3 : s.cpu.reg 13#5 = out.base := entry.registers ⟨3, by change 3 < 4; decide⟩
  have link : start.reg 1#5 = encodeContinuation p.code.base := by
    simpa [encodeContinuation] using regs 1#5 (by decide)
  have even : (encodeContinuation p.code.base).toNat % 2 = 0 := by
    unfold encodeContinuation Routine.address Routine.offset
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have natural := entry.baseAligned
    unfold encodeOffset
    simp only [BitVec.toNat_ofNat, Nat.reduceMod] at *
    omega
  have outside (a : Addr) (absent : ¬p.stack.Contains a) : start.mem.cells a = s.cpu.mem.cells a := by
    change (applySites s.cpu encodeFrameEnter).mem.cells a = _
    rw [mem]
    exact encode_frame_memory_outside s.cpu place.2.1 stackSize baseFrame a absent
  have disjoint := place.2.2.2.2.2.1
  have stackItems := disjoint.2 p.stack List.mem_cons_self items (by simp [c, Call.inputs])
  have stackData := disjoint.2 p.stack List.mem_cons_self data (by simp [c, Call.inputs])
  have stackScratch := (List.pairwise_cons.mp disjoint.1).1 scratch (by simp [c, Call.mutableRegions])
  have stackOut := (List.pairwise_cons.mp disjoint.1).1 out (by simp [c, Call.mutableRegions])
  have scratchItems := disjoint.2 scratch (by simp [c, Call.mutableRegions]) items (by simp [c, Call.inputs])
  have scratchData := disjoint.2 scratch (by simp [c, Call.mutableRegions]) data (by simp [c, Call.inputs])
  have agreement {r : Region} (apart : p.stack.Disjoint r) :
      RegionAgrees r s.cpu.mem.read8 start.mem.read8 :=
    fun addr held => read8_of_cell addr (outside addr (fun onStack => apart addr ⟨onStack,held⟩)).symm
  obtain ⟨⟨itemsAt, dataAt, wf, scratchAt⟩, sizeAt⟩ := valid
  have inner : MeasureCallEntry p (encodeContinuation p.code.base) items data scratch start := by
    refine ⟨?_, ?_, ?_, targetPC, link, even, scratchItems, scratchData⟩
    · simpa [a0] using regs 10#5 (by decide)
    · simpa [a1] using regs 11#5 (by decide)
    · simpa [a2] using regs 12#5 (by decide)
  refine ⟨inner, ⟨itemsAt.transport (agreement stackItems), dataAt.transport (agreement stackData), wf,
      scratchAt.transport (agreement stackScratch)⟩, sizeAt.transport (agreement stackOut),
    ?_, ?_, ?_, ?_, ?_, outside, ?_⟩
  · simpa [baseFrame] using regs 2#5 (by decide)
  · simpa [a0] using regs 9#5 (by decide)
  · simpa [a1] using regs 18#5 (by decide)
  · simpa [a2] using regs 19#5 (by decide)
  · simpa [a3] using regs 20#5 (by decide)
  · intro slot saved
    change (applySites s.cpu encodeFrameEnter).mem.read64 (p.stack.base + slot.2) = _
    rw [mem]
    simpa only [baseFrame] using encode_frame_saved_words s.cpu slot saved

#print axioms encode_nested_entry

end Rlp.RISCV64
