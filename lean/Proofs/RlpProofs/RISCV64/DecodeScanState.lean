import RlpProofs.RISCV64.DecodeRecordRun
import RlpProofs.RISCV64.DecodeTableEffects
import RlpProofs.ARM64.DecodeArena
import RlpProofs.ARM64.DecodeWrites

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

structure DecodeWorld where
  base : Addr
  source : Addr
  input : ByteArray
  output : Region
  footprint : Addr → Prop
  wireSize : input.size < 2^64

structure ScanFrame (w : DecodeWorld) (s : CPU) : Prop where
  arena : ARM64.DecodeArena w.footprint s.mem w.source w.input w.output
  wireReg : s.reg 12#5 = w.source
  tableReg : s.reg 14#5 = w.output.base+24#64
  capacity : s.reg 15#5 = BitVec.ofNat 64 (recordsThatFit w.output.bytes)

structure ScanPosition (w : DecodeWorld) (s : CPU) (pos stop : Nat)
    (fs : List (Frame w.input.size)) (logical physical : Array Record) : Prop where
  frame : ScanFrame w s
  stack : DecoderStack logical physical stop fs
  nested : NestedExtents stop fs
  table : ARM64.StoredRecords s.mem w.output.base physical
  space : physical.size ≤ recordsThatFit w.output.bytes
  count : s.reg 16#5 = BitVec.ofNat 64 physical.size
  cursor : s.reg 17#5 = BitVec.ofNat 64 pos
  endReg : s.reg 5#5 = BitVec.ofNat 64 stop
  parent : s.reg 6#5 = BitVec.ofNat 64 (parentLink fs)

theorem ScanFrame.capacityBound {w s} (h : ScanFrame w s) : recordsThatFit w.output.bytes < 2^64 := by
  have lim : w.output.bytes < 2^64 := h.arena.size.2.2.2.1
  unfold recordsThatFit
  omega

theorem ScanFrame.header {w s t} (h : ScanFrame w s) (f : DecodeHeaderFrame s t) : ScanFrame w t :=
  ⟨f.memory.symm ▸ h.arena,(f.registers 12 (by unfold DecodeHeaderSaved; decide)).trans h.wireReg,
    (f.registers 14 (by unfold DecodeHeaderSaved; decide)).trans h.tableReg,
    (f.registers 15 (by unfold DecodeHeaderSaved; decide)).trans h.capacity⟩

theorem ScanPosition.header {w s t pos stop fs a b} (h : ScanPosition w s pos stop fs a b)
    (f : DecodeHeaderFrame s t) : ScanPosition w t pos stop fs a b :=
  ⟨h.frame.header f,h.stack,h.nested,f.memory.symm ▸ h.table,h.space,
    (f.registers 16 (by unfold DecodeHeaderSaved; decide)).trans h.count,
    (f.registers 17 (by unfold DecodeHeaderSaved; decide)).trans h.cursor,
    (f.registers 5 (by unfold DecodeHeaderSaved; decide)).trans h.endReg,
    (f.registers 6 (by unfold DecodeHeaderSaved; decide)).trans h.parent⟩

theorem ScanPosition.room {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) (positive : 0 < b.size) :
    slotOffset b.size ≤ w.output.bytes := positive_slots_fit positive h.space

theorem ScanPosition.indexBound {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) : b.size < wordLimit-1 :=
  stored_index_bound h.space h.frame.arena.size.2.2.2.1

theorem ScanPosition.parentBound {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) : parentLink fs < wordLimit := by
  cases fs with
  | nil => change (2^64-1:Nat) < 2^64; decide
  | cons f _ =>
    have := h.stack.ordered.1
    have := h.stack.size
    have := h.indexBound
    change f.index < wordLimit
    omega

def DecodeScanMode (w : DecodeWorld) (s : CPU) (pos stop : Nat) (fs : List (Frame w.input.size))
    (rows : Array Record) (atTag : Bool) : Prop :=
  if atTag then s.pc = decodeAt w.base 0x2c ∧ pos < stop ∧ fs = [] ∧ s.reg 7#5 ≠ 0#64
  else s.pc = decodeAt w.base 0x172 ∧ s.reg 7#5 = 0#64 ∧ 0 < rows.size ∧ (pos < stop → fs ≠ [])

end Rlp.RISCV64
