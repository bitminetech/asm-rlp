import RlpProofs.ARM64.DecodeScanState
import RlpProofs.ARM64.DecodeCloseTest
import RlpProofs.ARM64.DecodeWrites

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

/-- A successful header enters its available record slot and establishes
the loop frame for the next cursor. The list case stores the live backlink. -/
theorem ScanPosition.emit {w s pos stop fs logical physical} (h : ScanPosition w s pos stop fs logical physical)
    (head : Head pos stop) (bound : stop ≤ w.input.size) (fields : DecodedHead w.base s (.item head.kind head.start head.length))
    (available : physical.size < recordsThatFit w.output.bytes) :
    let row := linkedRecord head fs
    ∃ t trace, ProtectedPrefix w.footprint w.base w.ret s trace t ∧ trace.length ≤ 12 ∧
      trace = emitEvents w.base s.sp w.output.base head.kind physical.size ++ [measureEvent (w.base+0x1b4) s.sp] ∧
      t.mem = storeRecord s.mem w.output.base (slotOffset physical.size) row ∧
      t.pc = w.base+0x1b8 ∧ t.readReg64 .x10 = 0 ∧ ScanFrame w t ∧
      StoredRecords t.mem w.output.base (physical.push row) ∧
      t.readReg64 .x6 = BitVec.ofNat 64 (physical.size+1) ∧
      t.readReg64 .x7 = BitVec.ofNat 64 (if head.kind = .bytes then head.start+head.length else head.start) ∧
      t.readReg64 .x8 = BitVec.ofNat 64 (if head.kind = .bytes then stop else head.start+head.length) ∧
      t.readReg64 .x9 = BitVec.ofNat 64 (if head.kind = .bytes then parentLink fs else physical.size) := by
  let row := linkedRecord head fs
  have room := h.newSlot available
  have limit : w.output.bytes < 2^64 := h.frame.arena.size.2.2.2.1
  have span := head.inside
  have total := w.wireSize
  have kindValue : (if row.kind = .bytes then 1 else s.readReg64 .x9) = BitVec.ofNat 64 row.items := by
    dsimp only [row,linkedRecord]; split <;> simp_all [h.parent]
  have itemBound : row.items < 2^64 := by
    change (if head.kind = .bytes then 1 else parentLink fs) < 2^64
    split
    · decide
    · exact h.parent_bound
  obtain ⟨write,own⟩ := h.frame.arena.slot_grants physical.size room
  obtain ⟨u,tr,p,L,shape,pc,live,mapped,mem,table,count,cursor,endReg,parent,sp,vec,keep⟩ :=
    decode_emit (ret := w.ret) row physical h.table fields.1 h.frame.mapped h.frame.live w.code h.frame.tableReg h.count
      (h.frame.capacity.symm ▸ available) (by omega) fields.2.2.1 fields.2.1 kindValue
      (by change head.start < 2^64; omega) (by change head.length < 2^64; omega) itemBound write own
  have U : ScanFrame w u := h.frame.update [6,7,8,9,12,14,17] (by decide) (by decide) keep
    (mem.symm ▸ h.frame.arena.store row room) mapped live sp vec (by
      intro addr outside; rw [mem]; exact storeRecord_outside h.frame.arena.size.1 _ _ _ room outside)
  obtain ⟨clear,atTest,zero,unchanged⟩ := decode_clear_root (ret := w.ret) pc mapped live w.code
  let t := (u.writeReg64 .x10 0).advancePC
  have T : ScanFrame w t := U.update [10] (by decide) (by decide) (fun r absent => unchanged r (by simpa using absent))
    U.arena mapped live rfl rfl (fun _ _ => rfl)
  have e7 : u.readReg64 .x7 = BitVec.ofNat 64 (if head.kind = .bytes then head.start+head.length else head.start) := by
    rw [cursor]
    dsimp only [row,linkedRecord]
    by_cases bytes : head.kind = .bytes
    · simp only [if_pos bytes]; exact fields.2.2.2 bytes
    · simp only [if_neg bytes]
  have e8 : u.readReg64 .x8 = BitVec.ofNat 64 (if head.kind = .bytes then stop else head.start+head.length) := by
    rw [endReg]
    dsimp only [row,linkedRecord]
    split <;> simp_all [h.endReg]
  have e9 : u.readReg64 .x9 = BitVec.ofNat 64 (if head.kind = .bytes then parentLink fs else physical.size) := by
    rw [parent]
    dsimp only [row,linkedRecord]
    split <;> simp_all [h.parent]
  exact ⟨t,_,p.append clear,by simp; omega,by simp only [shape,pc,sp,row,linkedRecord],mem,atTest,zero,T,table,
    (unchanged 6 (by decide)).trans count,(unchanged 7 (by decide)).trans e7,
    (unchanged 8 (by decide)).trans e8,(unchanged 9 (by decide)).trans e9⟩

/-- The full-buffer path reaches its error epilogue before the first store,
for either a byte string or a list. -/
theorem ScanPosition.noSlot {w s pos stop fs a b} (h : ScanPosition w s pos stop fs a b) (k : Kind)
    (pc : s.pc = w.base+BitVec.ofNat 64 (slotGuardAt k)) (full : recordsThatFit w.output.bytes ≤ b.size) :
    ∃ t trace, ProtectedPrefix w.footprint w.base w.ret s trace t ∧ trace.length = 2 ∧ trace = decodeStraight s.pc s.sp 2 ∧ t.mem = s.mem ∧
      t.pc = w.base+0x20c ∧ ScanFrame w t := by
  obtain ⟨t,tr,path,n,shape,loc,reg,mem,sp,live,v⟩ := decode_slot_guard (ret := w.ret) k pc h.frame.mapped h.frame.live w.code
  have size := h.index_bound
  have count : (s.readReg64 .x6).toNat = b.size := by
    rw [h.count]; apply Nat.mod_eq_of_lt; unfold wordLimit at size; omega
  rw [count,h.frame.capacity,if_neg (Nat.not_lt_of_ge full)] at loc
  exact ⟨t,tr,path,n,shape,mem,loc,h.frame.header (HeaderPreserved.of_regs reg mem live sp v)⟩

end Rlp.ARM64
