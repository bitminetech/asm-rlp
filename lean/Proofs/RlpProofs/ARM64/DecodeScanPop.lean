import RlpProofs.ARM64.DecodeScanOutcome
import RlpProofs.ARM64.DecodeCloseGuard

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def closeRow (rows : Array Record) (i : Nat) := rows.modify i fun r => {r with items := rows.size-i}

theorem ScanPosition.closeList {w s pos stop f fs logical physical}
    (h : ScanPosition w s pos stop (f::fs) logical physical) (pc : s.pc = w.base+0x1c8) :
    let logical' := closeRow logical f.index
    let physical' := closeRow physical f.index
    if fs = [] then ScanExecution w s (.ok logical') 9 [.close f.index physical.size,.publish physical.size]
      (closeEvents w.addresses f.index ++ publishEvents w.base w.original.sp w.output.base)
    else ∃ t trace, ProtectedPrefix w.footprint w.base w.ret s trace t ∧ trace.length = 11 ∧
      trace = closeEvents w.addresses f.index ++ restoreEvents w.base w.original.sp w.output.base (parentLink fs) ∧
      t.mem = (DecodeWrite.close f.index physical.size).apply w.output.base s.mem ∧
      t.pc = w.base+0x1b8 ∧ t.readReg64 .x10 = s.readReg64 .x10 ∧
      ScanPosition w t pos f.stop fs logical' physical' := by
  let rows := closeRow physical f.index
  let refs := closeRow logical f.index
  have size : rows.size = physical.size := by simp [rows,closeRow]
  have index : f.index < physical.size := by rw [h.stack.size]; exact h.stack.ordered.1
  have room := h.room (by omega)
  have current := h.stack.pop
  obtain ⟨rec,found,_,link,_⟩ := current.1
  have row : physical[f.index] = rec := by simpa [Array.getElem?_eq_getElem index] using found
  have parent : s.readReg64 .x9 = BitVec.ofNat 64 f.index := h.parent
  have cell : slotOffset f.index+24+8 ≤ w.output.bytes := by unfold slotOffset at *; omega
  have limit : w.output.bytes < 2^64 := h.frame.arena.size.2.2.2.1
  obtain ⟨u,tr1,p1,l1,shape1,pc1,up,live,mem,mapped,table,usp,uv,ur⟩ :=
    decode_pop_parent (ret := w.ret) physical f.index index h.table (by omega) pc h.frame.mapped h.frame.live w.code
      h.frame.tableReg h.count parent (h.frame.arena.readWord cell) (h.frame.arena.writeWord cell)
      (h.frame.arena.ownedWord cell)
  have U : ScanFrame w u := h.frame.update [9,12,14,17] (by decide) (by decide) ur
    (mem.symm ▸ h.frame.arena.put _ (by unfold slotOffset; omega) cell) mapped live usp uv
    (by intro a apart; rw [mem]; exact putWord_outside h.frame.arena.size.1 _ _ _ cell apart)
  have P : u.readReg64 .x9 = BitVec.ofNat 64 (parentLink fs) := by rw [up,row,link]
  have ⟨v,p2,pc2,vr,vm,vsp,vl,vv⟩ := decode_parent_guard (ret := w.ret) true pc1 mapped live w.code
  have keep := HeaderPreserved.of_regs vr vm vl vsp vv
  have V := U.header keep
  have prefixPath := p1.append p2
  have sz : (tr1++[measureEvent u.pc u.sp,measureEvent (u.pc+4) u.sp]).length = 7 := by simp [l1]
  have closeShape : tr1++[measureEvent u.pc u.sp,measureEvent (u.pc+4) u.sp] = closeEvents w.addresses f.index := by
    simp only [shape1,pc1,usp,h.frame.stack,closeEvents,DecodeWorld.addresses]; rfl
  have readV (r : BitVec 5) : v.readReg64 (.gpr r) = u.readReg64 (.gpr r) := by simp [Arm64.State.readReg64,vr]
  have vp : v.readReg64 .x9 = BitVec.ofNat 64 (parentLink fs) := (readV 9).trans P
  have preserved (r : BitVec 5) (away : r ∉ [9,12,14,17]) : v.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (readV r).trans (ur r away)
  have vc : v.readReg64 .x6 = BitVec.ofNat 64 rows.size := by rw [size]; exact (preserved 6 (by decide)).trans h.count
  have layout : StoredRecords v.mem w.output.base rows := vm.symm ▸ table
  have newStack : DecoderStack refs rows f.stop fs := current.2
  have nextSpace : rows.size ≤ recordsThatFit w.output.bytes := size.symm ▸ h.space
  have room' : slotOffset rows.size ≤ w.output.bytes := size.symm ▸ room
  cases fs with
  | nil =>
    simp only [if_pos rfl]
    have emptyLink : u.readReg64 .x9 = -1 := P
    rw [if_pos emptyLink] at pc2
    have equal : rows = refs := newStack.complete
    have done := V.publish rows pc2 vc layout room'
    have countEq : refs.size = physical.size := equal ▸ size
    rw [equal,countEq] at done
    exact ScanExecution.prepend (first := [.close f.index physical.size]) prefixPath (vm.trans mem) done (by rw [closeShape]) (by omega)
  | cons g gs =>
    simp only [List.cons_ne_nil,if_false]
    have gin : g.index < rows.size := by rw [newStack.size]; exact newStack.ordered.1
    have gSmall : g.index < wordLimit-1 := Nat.lt_trans gin (stored_index_bound nextSpace limit)
    have nonzero : u.readReg64 .x9 ≠ -1 := by
      intro endOfStack
      have eq := congrArg BitVec.toNat (P.symm.trans endOfStack)
      change g.index % (2^64) = 18446744073709551615 at eq
      unfold wordLimit at gSmall
      rw [Nat.mod_eq_of_lt (by omega)] at eq; omega
    rw [if_neg nonzero] at pc2
    have grant (j : Nat) (h : j ∈ [8,16]) : slotOffset g.index+j+8 ≤ w.output.bytes := by
      simp at h; unfold slotOffset at *; omega
    obtain ⟨r,atParent,span⟩ := newStack.parentEnd
    have actual : rows[g.index] = r := by simpa [Array.getElem?_eq_getElem gin] using atParent
    obtain ⟨t,tr3,p3,l3,shape3,pc3,t8,tm,tsp,tv,tl,tr⟩ := decode_restore_parent (ret := w.ret) rows g.index gin
      layout pc2 V.mapped V.live w.code V.tableReg vp (fun j hj => V.arena.readWord (grant j hj))
      (fun j hj => V.arena.ownedWord (grant j hj))
    have T : ScanFrame w t := V.update [8,13,15,17] (by decide) (by decide) tr
      (tm.symm ▸ V.arena) (tm.symm ▸ V.mapped) (tl.trans V.live) tsp tv (by intro a _; rw [tm])
    have endReg : t.readReg64 .x8 = BitVec.ofNat 64 f.stop := by rw [t8,actual,span]
    have nested := h.nested.pop.2.2
    exact ⟨t,_,prefixPath.append p3,by simp [l3,l1],by rw [closeShape,shape3,V.stack]; rfl,tm.trans (vm.trans mem),pc3,(tr 10 (by decide)).trans (preserved 10 (by decide)),
      ⟨T,newStack,nested,tm.symm ▸ layout,nextSpace,(tr 6 (by decide)).trans vc,
       (tr 7 (by decide)).trans ((preserved 7 (by decide)).trans h.cursor),endReg,(tr 9 (by decide)).trans vp⟩⟩

end Rlp.ARM64
