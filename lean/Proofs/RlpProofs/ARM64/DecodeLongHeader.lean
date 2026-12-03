import RlpProofs.ARM64.DecodeLongFinish
import RlpProofs.ARM64.DecodeLongEntry
import RlpProofs.ARM64.DecodeLongGuard
import RlpProofs.ARM64.DecodeLongInit

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Region)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def longHeaderEvents (base sp source : Addr) (input : ByteArray) (pos limit : Nat) (k : Kind)
    (w : Nat) (root : Bool) (bound : limit ≤ input.size) :=
  let leadingEvents := decodeStraight (base+BitVec.ofNat 64 (longEntry k)) sp (if k = .bytes then 3 else 2) ++
    longGuardEvents base sp (source+BitVec.ofNat 64 (pos+1)) w (limit-pos)
  if fit : pos+1+w ≤ limit then
    if input[pos+1]! = 0 then leadingEvents else
      let n := EthLib.Serialization.Rlp.readBigEndian input (pos+1) w 0 (by omega)
      (leadingEvents ++ (decodeStraight (base+0x108) sp 3 ++ lengthEvents base sp source (pos+1) w)) ++
        longFinishEvents base sp root k n (limit-pos-1-w)
  else leadingEvents

/-- Both long prefix ranges refine the strict reference, including leading
zero, root and nested error precedence, all eight length octets, and exact
record offsets on success. -/
theorem decode_long_header {P : Addr → Prop} {base ret source : Addr} {s : Arm64.State}
    {items : Region} {input : ByteArray} {pos limit : Nat} (here : pos < limit) (bound : limit ≤ input.size)
    (k : Kind) (w : Nat) (root : Bool) (positive : 0 < w) (small : w ≤ 8)
    (prefixed : ¬input[pos]'(by omega) < 0x80) (kind : prefixKind input[pos] = k) (width : prefixTag input[pos]-55 = w)
    (arena : DecodeArena P s.mem source input items) (pc : s.pc = base+BitVec.ofNat 64 (longEntry k))
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base)
    (wire : s.readReg64 .x2 = source) (cursor : s.readReg64 .x7 = BitVec.ofNat 64 pos)
    (remaining : (s.readReg64 .x11).toNat = limit-pos) (isRoot : s.readReg64 .x10 ≠ 0 ↔ root = true)
    (prefixValue : s.readReg64 .x12 = BitVec.ofNat 64 (longBias k+w)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 66 ∧ trace = longHeaderEvents base s.sp source input pos limit k w root bound ∧
      DecodedHead base t (headerResult (readHeader input pos limit here bound root)) ∧ HeaderPreserved s t := by
  rw [read_long_header input here bound root k w positive prefixed kind width]
  obtain ⟨a,tr1,p1,l1,q1,pc1,A⟩ := decode_long_entry (ret := ret) k w prefixValue pc mapped live code
  have AP : HeaderPreserved s a := ⟨fun r h => A.unchanged r (by simp at h ⊢; tauto),A.memory,A.live,A.stack,A.vectors⟩
  have a7 : a.readReg64 .x7 = BitVec.ofNat 64 pos := (A.unchanged 7 (by decide)).trans cursor
  have a2 : a.readReg64 .x2 = source := (A.unchanged 2 (by decide)).trans wire
  have a11 : (a.readReg64 .x11).toNat = limit-pos := (congrArg BitVec.toNat (A.unchanged 11 (by decide))).trans remaining
  have a14 : (a.readReg64 .x14).toNat = w := by rw [A.width]; exact Nat.mod_eq_of_lt (by omega)
  have address : a.readReg64 .x2+(a.readReg64 .x7+1) = source+BitVec.ofNat 64 (pos+1) := by
    rw [a2,a7,BitVec.ofNat_add]; rfl
  obtain ⟨b,tr2,p2,l2,q2,pc2,b15,br,bm,bsp,bv,bl⟩ := decode_long_guard (ret := ret) pc1
    (A.memory.symm ▸ mapped) (A.live.trans live) code (by
      intro fits
      rw [a14,a11] at fits
      rw [address,A.memory]
      exact ⟨arena.wireRead _ (by omega),arena.wireOwned _ (by omega)⟩)
  have BP : HeaderPreserved a b := ⟨fun r h => br r (by simp at h; tauto) (by simp at h; tauto),bm,bl,bsp,bv⟩
  have AB := AP.trans BP
  rw [pc] at q1
  rw [a14,a11,address,A.stack] at q2
  rw [a14,a11,address,A.memory] at pc2
  have pathAB := p1.append p2
  have countAB : (tr1++tr2).length ≤ 8 := by simp; omega
  by_cases fit : pos+1+w ≤ limit
  case neg =>
    rw [dif_neg fit]
    rw [if_pos (show limit-pos ≤ w by omega)] at pc2
    exact ⟨b,_,pathAB,by omega,by simp [longHeaderEvents,fit,q1,q2],pc2,AB⟩
  rw [dif_pos fit]
  rw [if_neg (show ¬limit-pos ≤ w by omega)] at pc2
  have inside : pos+1 < input.size := by omega
  have cell := arena.wire ⟨pos+1,inside⟩
  simp only [Nat.zero_add] at cell
  have zero : s.mem.read8 (source+BitVec.ofNat 64 (pos+1)) = 0 ↔ input[pos+1] = 0 := by
    rw [cell]; change input[pos+1].toBitVec = (0 : UInt8).toBitVec ↔ _; exact UInt8.toBitVec_inj
  simp only [zero] at pc2
  by_cases leading : input[pos+1] = 0
  · rw [if_pos leading] at pc2 ⊢
    exact ⟨b,_,pathAB,by omega,by simp [longHeaderEvents,fit,getElem!_pos input (pos+1) inside,leading,q1,q2],pc2,AB⟩
  rw [if_neg leading] at pc2 ⊢
  have bwidth : b.readReg64 .x14 = BitVec.ofNat 64 w := (br 14 (by decide) (by decide)).trans A.width
  have bstart : b.readReg64 .x15 = BitVec.ofNat 64 (pos+1) := by
    rw [b15 (by rw [a14,a11]; omega),a7,BitVec.ofNat_add]; rfl
  let n := EthLib.Serialization.Rlp.readBigEndian input (pos+1) w 0 (by omega)
  obtain ⟨c,tr3,p3,l3,q3,pc3,clen,cm,cl,csp,cv,cr⟩ := decode_long_length (ret := ret) input (pos+1) w positive small
    (by omega) pc2 (AB.memory.symm ▸ mapped) (AB.runtime.trans live) code
    (AB.memory.symm ▸ arena.wireRead) arena.wireOwned (AB.memory.symm ▸ arena.wire)
    ((br 2 (by decide) (by decide)).trans a2) bstart bwidth
  have CP : HeaderPreserved b c := ⟨fun r h => cr r (by simp at h ⊢; tauto),cm,cl.trans (AB.runtime.trans live).symm,csp,cv⟩
  have ABC := AB.trans CP
  have cwidth : c.readReg64 .x14 = BitVec.ofNat 64 w := (cr 14 (by decide)).trans bwidth
  have ckind : c.readReg64 .x17 = if k = .bytes then 1 else 2 :=
    (cr 17 (by decide)).trans ((br 17 (by decide) (by decide)).trans A.kind)
  have cleft : (c.readReg64 .x11).toNat = limit-pos :=
    (congrArg BitVec.toNat ((cr 11 (by decide)).trans (br 11 (by decide) (by decide)))).trans a11
  have croot : c.readReg64 .x10 ≠ 0 ↔ root = true := by
    have z : c.readReg64 .x10 = s.readReg64 .x10 := ABC.registers 10 (by decide)
    rw [z]; exact isRoot
  obtain ⟨t,tr4,p4,l4,q4,T,head⟩ := decode_long_finish (ret := ret) root k pos limit w n fit small pc3
    (ABC.memory.symm ▸ mapped) cl code ((cr 15 (by decide)).trans bstart) cwidth ckind clen cleft croot
  exact ⟨t,_,(pathAB.append p3).append p4,by simp at countAB ⊢; omega,by simp [longHeaderEvents,fit,getElem!_pos input (pos+1) inside,leading,q1,q2,q3,q4,csp,bsp,A.stack,n],head,ABC.trans T⟩

end Rlp.ARM64
