import RlpProofs.ARM64.DecodeHeader
import RlpProofs.ARM64.DecodeEmit
import RlpProofs.ARM64.DecodePop
import RlpProofs.ARM64.DecodeRestore
import RlpProofs.DecoderOuter

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Region)

set_option maxRecDepth 16384

structure DecodeWorld where
  footprint : Addr → Prop
  base : Addr
  ret : Addr
  source : Addr
  input : ByteArray
  output : Region
  original : Arm64.State
  code : CodeProtected footprint base
  wireSize : input.size < 2^64

/-- Frame and loan invariants shared by every iteration, including the
transient state immediately after updating an output record. -/
structure ScanFrame (w : DecodeWorld) (s : Arm64.State) : Prop where
  arena : DecodeArena w.footprint s.mem w.source w.input w.output
  mapped : (program w.base).CodeLoaded s.mem
  live : s.status = .Running
  outputReg : s.readReg64 .x1 = w.output.base
  wireReg : s.readReg64 .x2 = w.source
  tableReg : s.readReg64 .x4 = w.output.base+24
  capacity : (s.readReg64 .x5).toNat = recordsThatFit w.output.bytes
  stack : s.sp = w.original.sp
  saved : nonvolatile s = nonvolatile w.original
  vectors : s.vregs = w.original.vregs
  outside : ∀ a, ¬w.output.Contains a → s.mem.read8 a = w.original.mem.read8 a

/-- During a depth-first scan, the actual table encodes the parent links of
the open lists. The remaining record fields agree with the logical table. -/
structure ScanPosition (w : DecodeWorld) (s : Arm64.State) (pos stop : Nat)
    (fs : List (Frame w.input.size)) (logical physical : Array Record) : Prop where
  frame : ScanFrame w s
  stack : DecoderStack logical physical stop fs
  nested : NestedExtents stop fs
  table : StoredRecords s.mem w.output.base physical
  space : physical.size ≤ recordsThatFit w.output.bytes
  count : s.readReg64 .x6 = BitVec.ofNat 64 physical.size
  cursor : s.readReg64 .x7 = BitVec.ofNat 64 pos
  endReg : s.readReg64 .x8 = BitVec.ofNat 64 stop
  parent : s.readReg64 .x9 = BitVec.ofNat 64 (parentLink fs)

/-- Instructions in the decoder clobber only x0 through x17. -/
theorem decoder_nonvolatile {s t : Arm64.State} (kept : ∀ r : BitVec 5, 18 ≤ r.toNat →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : nonvolatile t = nonvolatile s := by
  funext i
  apply kept
  have hi := i.isLt
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 18+i.val < 2^5)]
  omega

theorem ScanFrame.header {w : DecodeWorld} {s t : Arm64.State} (h : ScanFrame w s) (p : HeaderPreserved s t) :
    ScanFrame w t := by
  refine ⟨p.memory.symm ▸ h.arena,p.memory.symm ▸ h.mapped,p.runtime.trans h.live,
    (p.registers 1 (by decide)).trans h.outputReg,(p.registers 2 (by decide)).trans h.wireReg,
    (p.registers 4 (by decide)).trans h.tableReg,
    (congrArg BitVec.toNat (p.registers 5 (by decide))).trans h.capacity,p.stack.trans h.stack,
    (decoder_nonvolatile ?_).trans h.saved,p.vectors.trans h.vectors,?_⟩
  · intro r high
    apply p.registers
    intro member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with e|e|e|e|e|e|e|e <;> subst r <;> contradiction
  · intro a outside
    rw [p.memory]; exact h.outside a outside

theorem ScanPosition.header {w s t pos stop fs a b} (h : ScanPosition w s pos stop fs a b)
    (p : HeaderPreserved s t) : ScanPosition w t pos stop fs a b :=
  ⟨h.frame.header p,h.stack,h.nested,p.memory.symm ▸ h.table,h.space,
    (p.registers 6 (by decide)).trans h.count,(p.registers 7 (by decide)).trans h.cursor,
    (p.registers 8 (by decide)).trans h.endReg,(p.registers 9 (by decide)).trans h.parent⟩

theorem ScanPosition.room {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) (nonempty : 0 < b.size) :
    slotOffset b.size ≤ w.output.bytes := positive_slots_fit nonempty h.space

theorem ScanPosition.newSlot {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b)
    (space : b.size < recordsThatFit w.output.bytes) : slotOffset (b.size+1) ≤ w.output.bytes :=
  positive_slots_fit (by omega) (by omega)

theorem ScanPosition.index_bound {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) : b.size < wordLimit-1 :=
  stored_index_bound h.space h.frame.arena.size.2.2.2.1

theorem ScanPosition.parent_bound {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) : parentLink fs < wordLimit := by
  cases fs with
  | nil => change (2^64-1:Nat) < 2^64; decide
  | cons f fs =>
    have less := h.stack.ordered.1
    have sizes := h.stack.size
    have lim := h.index_bound
    change f.index < wordLimit
    omega

theorem ScanFrame.update {w s t} (h : ScanFrame w s) (changed : List (BitVec 5))
    (low : ∀ r ∈ changed, r.toNat < 18) (arguments : ∀ r ∈ ([1,2,4,5] : List (BitVec 5)), r ∉ changed)
    (keep : ∀ r, r ∉ changed → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))
    (arena : DecodeArena w.footprint t.mem w.source w.input w.output) (mapped : (program w.base).CodeLoaded t.mem)
    (running : t.status = .Running) (sp : t.sp = s.sp) (v : t.vregs = s.vregs)
    (frame : ∀ a, ¬w.output.Contains a → t.mem.read8 a = s.mem.read8 a) : ScanFrame w t := by
  exact ⟨arena,mapped,running,(keep 1 (arguments 1 (by decide))).trans h.outputReg,
    (keep 2 (arguments 2 (by decide))).trans h.wireReg,(keep 4 (arguments 4 (by decide))).trans h.tableReg,
    (congrArg BitVec.toNat (keep 5 (arguments 5 (by decide)))).trans h.capacity,sp.trans h.stack,
    (decoder_nonvolatile (fun r high => keep r (fun member => Nat.not_lt_of_ge high (low r member)))).trans h.saved,
    v.trans h.vectors,fun a outside => (frame a outside).trans (h.outside a outside)⟩

theorem DecodeArena.slot_grants {P m src bytes output} (h : DecodeArena P m src bytes output) (i : Nat)
    (space : slotOffset (i+1) ≤ output.bytes) :
    (∀ j ∈ ([0,8,16,24] : List Addr), m.canWrite ((output.base+BitVec.ofNat 64 (slotOffset i))+j) 8 = true) ∧
    (∀ j ∈ ([0,8,16,24] : List Addr), ∀ m, m < 8 → P ((output.base+BitVec.ofNat 64 (slotOffset i))+j+BitVec.ofNat 64 m)) := by
  have write (n : Nat) (hn : n ≤ 24) := h.writeWord (off := slotOffset i+n) (by unfold slotOffset at *; omega)
  have owned (n : Nat) (hn : n ≤ 24) := h.ownedWord (off := slotOffset i+n) (by unfold slotOffset at *; omega)
  constructor
  · intro j member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    all_goals first
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using write 0 (by decide)
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using write 8 (by decide)
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using write 16 (by decide)
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using write 24 (by decide)
  · intro j member lane hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    all_goals first
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using owned 0 (by decide) lane hl
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using owned 8 (by decide) lane hl
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using owned 16 (by decide) lane hl
      | simpa only [BitVec.ofNat_add,BitVec.add_assoc] using owned 24 (by decide) lane hl

end Rlp.ARM64
