import RlpProofs.ARM64.DecodeScanEmit
import RlpProofs.ARM64.DecodeScanPop

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384

/-- At the first item the prologue enters the parser directly. Every later
iteration starts at the close test, with x10 cleared and a nonempty table. -/
inductive ScanStart (w : DecodeWorld) (s : Arm64.State) (pos stop : Nat)
    (fs : List (Frame w.input.size)) (records : Array Record) : Prop where
  | start (pc : s.pc = w.base+0x38) (here : pos < stop) (root : s.readReg64 .x10 ≠ 0 ↔ fs.isEmpty = true)
  | check (pc : s.pc = w.base+0x1b8) (zero : s.readReg64 .x10 = 0)
      (nonempty : 0 < records.size) (nested : pos < stop → fs ≠ [])

theorem ScanPosition.prepare {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b)
    (mode : ScanStart w s pos stop fs b) (here : pos < stop) (span : stop ≤ w.input.size) :
    ∃ t tr, ProtectedPrefix w.footprint w.base w.ret s tr t ∧ tr.length ≤ 2 ∧ tr = scanApproach w.addresses s.pc ∧ t.mem = s.mem ∧
      t.pc = w.base+0x38 ∧ ScanPosition w t pos stop fs a b ∧ (t.readReg64 .x10 ≠ 0 ↔ fs.isEmpty = true) := by
  cases mode with
  | start pc _ root => exact ⟨s,[],.empty _,by decide,by rw [pc]; exact (scanApproach_start _).symm,rfl,pc,h,root⟩
  | check pc zero _ nested =>
    obtain ⟨t,path,loc,reg,mem,sp,v,live⟩ := decode_close_test (ret := w.ret) pc h.frame.mapped h.frame.live w.code
    have sizes := w.wireSize
    have diff : s.readReg64 .x7 ≠ s.readReg64 .x8 := by
      intro same
      rw [h.cursor,h.endReg] at same
      have eq := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : pos < 2^64),Nat.mod_eq_of_lt (by omega : stop < 2^64)] at eq
      omega
    rw [if_neg diff] at loc
    have keep := HeaderPreserved.of_regs reg mem live sp v
    have nextZero : t.readReg64 .x10 = 0 := (keep.registers 10 (by decide)).trans zero
    have notNil := nested here
    refine ⟨t,_,path,by change (2:Nat) ≤ 2; decide,by rw [pc]; rw [scanApproach_check w.addresses]; simp [checkEvents,DecodeWorld.addresses,decodeStraight,h.frame.stack,BitVec.add_assoc],mem,loc,h.header keep,?_⟩
    cases fs <;> simp_all

theorem ScanPosition.atEnd {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b)
    (mode : ScanStart w s pos stop fs b) (endOfList : pos = stop) :
    ∃ t trace, ProtectedPrefix w.footprint w.base w.ret s trace t ∧ trace.length = 2 ∧ trace = scanApproach w.addresses s.pc ∧ t.mem = s.mem ∧
      t.pc = w.base+0x1c0 ∧ ScanPosition w t pos stop fs a b ∧ 0 < b.size ∧ t.readReg64 .x10 = 0 := by
  cases mode with
  | start _ here _ => omega
  | check pc zero nonzero _ =>
    obtain ⟨t,path,loc,reg,mem,sp,v,live⟩ := decode_close_test (ret := w.ret) pc h.frame.mapped h.frame.live w.code
    have same : s.readReg64 .x7 = s.readReg64 .x8 := by rw [h.cursor,h.endReg,endOfList]
    rw [if_pos same] at loc
    have keep := HeaderPreserved.of_regs reg mem live sp v
    exact ⟨t,_,path,rfl,by rw [pc]; rw [scanApproach_check w.addresses]; simp [checkEvents,DecodeWorld.addresses,decodeStraight,h.frame.stack,BitVec.add_assoc],mem,loc,h.header keep,nonzero,(keep.registers 10 (by decide)).trans zero⟩

/-- Refine the closing sentinel test using the logical stack invariant and
the real table capacity. -/
theorem ScanPosition.parentTest {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b)
    (pc : s.pc = w.base+0x1c0) :
    ∃ t trace, ProtectedPrefix w.footprint w.base w.ret s trace t ∧ trace.length = 2 ∧ trace = decodeStraight (w.base+0x1c0) w.original.sp 2 ∧ t.mem = s.mem ∧
      t.pc = (if fs = [] then w.base+0x1f4 else w.base+0x1c8) ∧
      ScanPosition w t pos stop fs a b ∧ t.readReg64 .x10 = s.readReg64 .x10 := by
  obtain ⟨t,path,loc,reg,mem,sp,live,v⟩ := decode_parent_guard (ret := w.ret) false pc h.frame.mapped h.frame.live w.code
  have keep := HeaderPreserved.of_regs reg mem live sp v
  refine ⟨t,_,path,rfl,by rw [pc,h.frame.stack]; rfl,mem,?_,h.header keep,keep.registers 10 (by decide)⟩
  cases fs with
  | nil =>
    have empty : s.readReg64 .x9 = -1 := h.parent
    rw [if_pos empty] at loc; exact loc
  | cons f rest =>
    have size := h.index_bound
    have fi := h.stack.ordered.1
    have count := h.stack.size
    have nonzero : s.readReg64 .x9 ≠ -1 := by
      intro eq
      have k := congrArg BitVec.toNat (h.parent.symm.trans eq)
      change f.index % (2^64) = 18446744073709551615 at k
      unfold wordLimit at size
      rw [Nat.mod_eq_of_lt (by omega)] at k; omega
    rw [if_neg nonzero] at loc
    exact loc

end Rlp.ARM64
