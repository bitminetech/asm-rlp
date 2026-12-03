import RlpProofs.ARM64.DecodeLongRoot
import RlpProofs.ARM64.DecodeLongAvailable
import RlpProofs.ARM64.DecodeLongExtent
import RlpProofs.ARM64.DecodeLongPayload

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def longFinishEvents (base sp : Addr) (root : Bool) (kind : Kind) (length capacity : Nat) :=
  let first := decodeStraight (base+0x128) sp (if root then 4 else 2)
  if root = true ∧ length < 56 then first else
    let leadingEvents := (first ++ decodeStraight (base+0x138) sp 2) ++ longExtentEvents base sp root length capacity
    if capacity < length then leadingEvents else if root = true ∧ length < capacity then leadingEvents
    else leadingEvents ++ longPayloadEvents base sp kind length

/-- All post-length validation in the linked long decoder, including the
different root and nested error priorities. -/
theorem decode_long_finish {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (root : Bool) (k : Kind) (pos limit w n : Nat) (room : pos+1+w ≤ limit) (small : w ≤ 8)
    (pc : s.pc = base+0x128) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (start : s.readReg64 .x15 = BitVec.ofNat 64 (pos+1)) (width : s.readReg64 .x14 = BitVec.ofNat 64 w)
    (kind : s.readReg64 .x17 = if k = .bytes then 1 else 2) (len : (s.readReg64 .x13).toNat = n)
    (remaining : (s.readReg64 .x11).toNat = limit-pos) (isRoot : s.readReg64 .x10 ≠ 0 ↔ root = true) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 15 ∧
      trace = longFinishEvents base s.sp root k n (limit-pos-1-w) ∧ HeaderPreserved s t ∧
      DecodedHead base t (if root = true ∧ n < 56 then .error .nonCanonical
        else if limit-pos-1-w < n then .error .truncated
        else if root = true ∧ n < limit-pos-1-w then .error .trailingBytes
        else if n < 56 then .error .nonCanonical else .item k (pos+1+w) n) := by
  obtain ⟨a,tr1,p1,l1,q1,pc1,a15,ar,am,asp,av,al⟩ := decode_long_root (ret := ret) pc mapped live code
  have A : HeaderPreserved s a := ⟨fun r h => ar r (by simp at h; tauto),am,al,asp,av⟩
  have rootBit : (s.readReg64 .x10 != 0) = root := Bool.eq_iff_iff.mpr (by simpa using isRoot)
  have qroot : tr1 = decodeStraight (base+0x128) s.sp (if root then 4 else 2) := by
    rw [←rootBit]
    simpa only [bne_iff_ne,ne_eq,ite_not] using q1
  simp only [isRoot,len] at pc1
  by_cases rootShort : root = true ∧ n < 56
  · rw [if_pos rootShort] at pc1 ⊢
    exact ⟨a,tr1,p1,by omega,by simpa [longFinishEvents,rootShort] using qroot,A,pc1⟩
  rw [if_neg rootShort] at pc1 ⊢
  have awidth : a.readReg64 .x14 = BitVec.ofNat 64 w := (ar 14 (by decide)).trans width
  have wn : (a.readReg64 .x14).toNat = w := by rw [awidth]; exact Nat.mod_eq_of_lt (by omega)
  have asum : (a.readReg64 .x11).toNat = limit-pos := (congrArg BitVec.toNat (ar 11 (by decide))).trans remaining
  obtain ⟨b,tr2,p2,l2,q2,pc2,available,br,bm,bsp,bv,bl⟩ := decode_long_available (ret := ret) pc1
    (am.symm ▸ mapped) (al.trans live) code (by rw [wn,asum]; omega)
  have B : HeaderPreserved a b := ⟨fun r h => br r (by simp at h; tauto),bm,bl,bsp,bv⟩
  have blen : (b.readReg64 .x13).toNat = n := (congrArg BitVec.toNat ((br 13 (by decide)).trans (ar 13 (by decide)))).trans len
  have bflag : b.readReg64 .x10 ≠ 0 ↔ root = true := by
    have h : b.readReg64 .x10 = s.readReg64 .x10 := (br 10 (by decide)).trans (ar 10 (by decide))
    rw [h]; exact isRoot
  rw [wn,asum] at available
  obtain ⟨c,tr3,p3,l3,q3,pc3,cr,cm,csp,cv,cl⟩ := decode_long_extent (ret := ret) pc2
    ((bm.trans am).symm ▸ mapped) (bl.trans (al.trans live)) code
  have bbit : (b.readReg64 .x10 != 0) = root := Bool.eq_iff_iff.mpr (by simpa using bflag)
  rw [bbit,blen,available,bsp,asp] at q3
  rw [asp] at q2
  have C := HeaderPreserved.of_regs cr cm cl csp cv
  have prefixPath := (p1.append p2).append p3
  have soFar : ((tr1++tr2)++tr3).length ≤ 10 := by simp; omega
  have ABC := (A.trans B).trans C
  simp only [blen,bflag,available] at pc3
  by_cases chopped : limit-pos-1-w < n
  · rw [if_pos chopped] at pc3 ⊢
    exact ⟨c,_,prefixPath,by omega,by simp [longFinishEvents,rootShort,chopped,qroot,q2,q3,List.append_assoc],ABC,pc3⟩
  rw [if_neg chopped] at pc3 ⊢
  by_cases trailing : root = true ∧ n < limit-pos-1-w
  · rw [if_pos trailing] at pc3 ⊢
    exact ⟨c,_,prefixPath,by omega,by simp only [longFinishEvents,if_neg rootShort,if_neg chopped,if_pos trailing,qroot,q2,q3],ABC,pc3⟩
  rw [if_neg trailing] at pc3 ⊢
  have readC (r : BitVec 5) : c.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by simp [Arm64.State.readReg64,cr]
  have ck : c.readReg64 .x17 = if k = .bytes then 1 else 2 :=
    (readC 17).trans ((br 17 (by decide)).trans ((ar 17 (by decide)).trans kind))
  have c15 : c.readReg64 .x15 = BitVec.ofNat 64 (pos+1+w) := by
    calc
      _ = a.readReg64 .x15 := (readC 15).trans (br 15 (by decide))
      _ = _ := by simp only [a15,start,width,BitVec.ofNat_add]
  have c13 : (c.readReg64 .x13).toNat = n := (congrArg BitVec.toNat (readC 13)).trans blen
  obtain ⟨d,tr4,p4,l4,q4,head,D⟩ := decode_long_payload (ret := ret) k (pos+1+w) n pc3
    (ABC.memory.symm ▸ mapped) (ABC.runtime.trans live) code ck c15 c13
  exact ⟨d,_,prefixPath.append p4,by simp at soFar ⊢; omega,by simp [longFinishEvents,rootShort,chopped,trailing,qroot,q2,q3,q4,csp,bsp,asp,List.append_assoc],ABC.trans D,head⟩

end Rlp.ARM64
