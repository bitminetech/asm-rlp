import RlpProofs.ARM64.DecodeAdvance
import RlpProofs.ARM64.DecodeTable

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

private theorem reg_eq {s t : Arm64.State} (eq : t.regs = s.regs) (sp : t.sp = s.sp) (r : Arm64.Reg) :
    t.readReg64 r = s.readReg64 r := by cases r <;> simp [Arm64.State.readReg64,eq,sp]

def emitEvents (base sp items : Addr) (k : Kind) (count : Nat) :=
  let store := base+BitVec.ofNat 64 (recordStoresAt k)
  let dest := items+BitVec.ofNat 64 (slotOffset count)
  ((decodeStraight (base+BitVec.ofNat 64 (slotGuardAt k)) sp 2 ++
      decodeStraight (base+BitVec.ofNat 64 (slotGuardAt k+8)) sp (if k = .bytes then 3 else 2)) ++
    [pairStoreEvent store sp dest,pairStoreEvent (store+4) sp (dest+16)]) ++
    decodeStraight (base+BitVec.ofNat 64 (recordStoresAt k+8)) sp (if k = .bytes then 3 else 4)

/-- Retires an entire available record slot for either kind. The trace includes
the capacity check, exact two stores, and entry to the list closing code. -/
theorem decode_emit {P : Addr → Prop} {base ret items : Addr} {s : Arm64.State} (r : Record)
    (rows : Array Record) (table : StoredRecords s.mem items rows)
    (pc : s.pc = base+BitVec.ofNat 64 (slotGuardAt r.kind)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (tablePtr : s.readReg64 .x4 = items+24) (idx : s.readReg64 .x6 = BitVec.ofNat 64 rows.size)
    (fits : rows.size < (s.readReg64 .x5).toNat) (extent : slotOffset (rows.size+1) ≤ 2^64)
    (start : s.readReg64 .x15 = BitVec.ofNat 64 r.offset) (length : s.readReg64 .x13 = BitVec.ofNat 64 r.length)
    (itemsValue : (if r.kind = .bytes then 1 else s.readReg64 .x9) = BitVec.ofNat 64 r.items)
    (offBound : r.offset < 2^64) (lenBound : r.length < 2^64) (countBound : r.items < 2^64)
    (write : ∀ j ∈ [0,8,16,24], s.mem.canWrite ((items+BitVec.ofNat 64 (slotOffset rows.size))+j) 8 = true)
    (own : ∀ j ∈ [0,8,16,24], ∀ lane, lane < 8 →
      P (((items+BitVec.ofNat 64 (slotOffset rows.size))+j)+BitVec.ofNat 64 lane)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 11 ∧ trace = emitEvents base s.sp items r.kind rows.size ∧
      t.pc = base+0x1b4 ∧ t.status = .Running ∧ (program base).CodeLoaded t.mem ∧
      t.mem = storeRecord s.mem items (slotOffset rows.size) r ∧ StoredRecords t.mem items (rows.push r) ∧
      t.readReg64 .x6 = BitVec.ofNat 64 (rows.size+1) ∧
      t.readReg64 .x7 = (if r.kind = .bytes then s.readReg64 .x16 else BitVec.ofNat 64 r.offset) ∧
      t.readReg64 .x8 = (if r.kind = .bytes then s.readReg64 .x8 else BitVec.ofNat 64 (r.offset+r.length)) ∧
      t.readReg64 .x9 = (if r.kind = .bytes then s.readReg64 .x9 else BitVec.ofNat 64 rows.size) ∧
      t.sp = s.sp ∧ t.vregs = s.vregs ∧ ∀ k : BitVec 5, k ∉ [6,7,8,9,12,14,17] →
        t.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  obtain ⟨a,first,guardPath,lenA,q1,branch,ag,am,asp,al,av⟩ := decode_slot_guard (ret := ret) r.kind pc mapped live code
  have bound : rows.size < 2^64 := by unfold slotOffset at extent; omega
  have less : (s.readReg64 .x6).toNat < (s.readReg64 .x5).toNat := by
    simpa only [idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] using fits
  rw [if_pos less] at branch
  obtain ⟨b,second,location,lenB,q2,atStores,B,bm,bl,bsp,bv⟩ := decode_slot_address (ret := ret) r.kind branch
    (am.symm ▸ mapped) (al.trans live) code
  have b17 : b.readReg64 .x17 = items+BitVec.ofNat 64 (slotOffset rows.size) := by
    rw [B.address,reg_eq ag asp,reg_eq ag asp,tablePtr,idx,BitVec.shiftLeft_eq_mul_twoPow]
    change items+BitVec.ofNat 64 24+(BitVec.ofNat 64 rows.size*BitVec.ofNat 64 32) = _
    rw [←BitVec.ofNat_mul,BitVec.add_assoc,←BitVec.ofNat_add,Nat.mul_comm rows.size]
    rfl
  have sameB (k : BitVec 5) (h : k ∉ [12,14,17]) :
      b.readReg64 (.gpr k) = s.readReg64 (.gpr k) := (B.saved k h).trans (reg_eq ag asp _)
  have bCount : b.readReg64 (.gpr (recordCountReg r.kind)) = BitVec.ofNat 64 r.items := by
    rw [B.count,reg_eq ag asp]; exact itemsValue
  obtain ⟨c,stores,cpc,cm,cg,csp,cv,cl,codeC⟩ := decode_record_stores (ret := ret) (slotOffset rows.size) r
    atStores ((bm.trans am).symm ▸ mapped) bl code b17 B.kind ((sameB 15 (by decide)).trans start)
    ((sameB 13 (by decide)).trans length) bCount (by rw [bm,am]; exact write) own
  obtain ⟨t,last,advance,lastLen,q4,close,T,tm,tl⟩ := decode_after_store (ret := ret) r.kind cpc codeC (cl.trans bl) code
  have memory : t.mem = storeRecord s.mem items (slotOffset rows.size) r := by rw [tm,cm,bm,am]
  have sc (k : BitVec 5) (h : k ∉ [12,14,17]) :
      c.readReg64 (.gpr k) = s.readReg64 (.gpr k) := (reg_eq cg csp _).trans (sameB k h)
  have c6 : c.readReg64 .x6 = BitVec.ofNat 64 rows.size := (sc 6 (by decide)).trans idx
  have c8 : c.readReg64 .x8 = s.readReg64 .x8 := sc 8 (by decide)
  have c9 : c.readReg64 .x9 = s.readReg64 .x9 := sc 9 (by decide)
  have c13 : c.readReg64 .x13 = BitVec.ofNat 64 r.length := (sc 13 (by decide)).trans length
  have c15 : c.readReg64 .x15 = BitVec.ofNat 64 r.offset := (sc 15 (by decide)).trans start
  have c16 : c.readReg64 .x16 = s.readReg64 .x16 := sc 16 (by decide)
  have path := ((guardPath.append location).append stores).append advance
  refine ⟨t,_,path,by simp [lenA]; omega,by simp only [emitEvents,q1,q2,q4,pc,branch,atStores,cpc,csp,bsp,asp],close,tl,tm.symm ▸ codeC,memory,
    memory.symm ▸ table.append r extent offBound lenBound countBound,?_,?_,?_,?_,
    T.stack.trans (csp.trans (bsp.trans asp)),T.vectors.trans (cv.trans (bv.trans av)),?_⟩
  · rw [T.records,c6,BitVec.ofNat_add]; rfl
  · rw [T.cursor,c16,c15]
  · rw [T.limit,c8,c15,c13,BitVec.ofNat_add]
  · rw [T.parent,c9,c6]
  · intro k kept
    have old : k ∉ [6,7,8,9] := by simp at kept ⊢; tauto
    have other : k ∉ [12,14,17] := by simp at kept ⊢; tauto
    exact (T.saved k old).trans (sc k other)

end Rlp.ARM64
