import RlpProofs.ARM64.DecodeCompare

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Rlp.Reference

set_option maxRecDepth 16384

inductive PrefixBoundary where | shortString | longString | shortList

def PrefixBoundary.pc : PrefixBoundary → Nat
  | .shortString => 0x64 | .longString => 0xac | .shortList => 0xc0

def PrefixBoundary.tag : PrefixBoundary → Nat
  | .shortString => 0xb7 | .longString => 0xbf | .shortList => 0xf7

def PrefixBoundary.next : PrefixBoundary → Nat
  | .shortString => 0xac | .longString => 0xc0 | .shortList => 0xec

private def PrefixBoundary.delta : PrefixBoundary → Addr
  | .shortString => 0x44 | .longString => 0x10 | .shortList => 0x28

private theorem prefix_boundary {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (edge : PrefixBoundary)
    (pc : s.pc = base+BitVec.ofNat 64 edge.pc) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t, ProtectedPrefix P base ret s [measureEvent s.pc s.sp,measureEvent (s.pc+4) s.sp] t ∧
      t.pc = (if edge.tag < (s.readReg64 .x12).toNat then base+BitVec.ofNat 64 edge.next
        else base+BitVec.ofNat 64 (edge.pc+8)) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.vregs = s.vregs := by
  have h := compare_branch (ret := ret) (off := edge.pc) 12 (.imm (BitVec.ofNat 12 edge.tag)) .gt edge.delta
    (by cases edge <;> decide) (by cases edge <;> decide +kernel) (by cases edge <;> decide +kernel) pc mapped live code
  refine ⟨_,h,?_,rfl,rfl,rfl,rfl,rfl⟩
  have number : ((BitVec.ofNat 12 edge.tag).zeroExtend 64).toNat = edge.tag := by cases edge <;> rfl
  change (if decide ((BitVec.zeroExtend 64 (BitVec.ofNat 12 edge.tag)).toNat < (s.readReg64 .x12).toNat)
    then s.pc + 4 + edge.delta else s.pc + 8) = _
  rw [number,pc]
  by_cases gt : edge.tag < (s.readReg64 .x12).toNat
  all_goals simp only [decide_eq_true_eq,gt,ite_true,ite_false]
  all_goals cases edge <;> simp [PrefixBoundary.pc,PrefixBoundary.next,PrefixBoundary.delta,BitVec.add_assoc]

def prefixedPC (b : Nat) : Nat :=
  if b ≤ 0xb7 then 0x6c else if b ≤ 0xbf then 0xb4 else if b ≤ 0xf7 then 0xc8 else 0xec

/-- The prefixed wire byte selects one of all four canonical prefix ranges.
The classifier touches no data and leaves every general register unchanged. -/
theorem decode_classify {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 6 ∧ trace = classifyEvents base s.sp (s.readReg64 .x12).toNat ∧
      t.pc = base+BitVec.ofNat 64 (prefixedPC (s.readReg64 .x12).toNat) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status := by
  obtain ⟨a,first,ac,ar,am,as',al,av⟩ := prefix_boundary (ret := ret) .shortString pc mapped live code
  have firstPC : a.pc = if 0xb7 < (s.readReg64 .x12).toNat then base+0xac else base+0x6c := ac
  by_cases short : (s.readReg64 .x12).toNat ≤ 0xb7
  · exact ⟨a,_,first,by change (2:Nat) ≤ 6; decide,by simp [classifyEvents,short,pc,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,by simpa [prefixedPC,short,Nat.not_lt_of_ge short] using firstPC,
      ar,am,as',av,al⟩
  rw [if_pos (Nat.lt_of_not_ge short)] at firstPC
  obtain ⟨b,second,bc,br,bm,bs,bl,bv⟩ := prefix_boundary (ret := ret) .longString firstPC
    (am.symm ▸ mapped) (al.trans live) code
  have a12 : a.readReg64 .x12 = s.readReg64 .x12 := by simp [Arm64.State.readReg64,ar]
  have pastBytes : b.pc = if 0xbf < (s.readReg64 .x12).toNat then base+0xc0 else base+0xb4 := by
    rw [←a12]; exact bc
  by_cases string : (s.readReg64 .x12).toNat ≤ 0xbf
  · exact ⟨b,_,first.append second,by change (4:Nat) ≤ 6; decide,by simp [classifyEvents,short,string,pc,firstPC,as',decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,
      by simpa [prefixedPC,short,string,Nat.not_lt_of_ge string] using pastBytes,
      br.trans ar,bm.trans am,bs.trans as',bv.trans av,bl.trans al⟩
  rw [if_pos (Nat.lt_of_not_ge string)] at pastBytes
  obtain ⟨c,third,cc,cr,cm,cs,cl,cv⟩ := prefix_boundary (ret := ret) .shortList pastBytes
    ((bm.trans am).symm ▸ mapped) (bl.trans (al.trans live)) code
  have b12 : b.readReg64 .x12 = s.readReg64 .x12 := by simp [Arm64.State.readReg64,br,ar]
  have lists : c.pc = if 0xf7 < (s.readReg64 .x12).toNat then base+0xec else base+0xc8 := by
    rw [←b12]; exact cc
  refine ⟨c,_,(first.append second).append third,by change (6:Nat) ≤ 6; decide,by simp [classifyEvents,short,string,pc,firstPC,pastBytes,as',bs,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,cr.trans (br.trans ar),
    cm.trans (bm.trans am),cs.trans (bs.trans as'),cv.trans (bv.trans av),cl.trans (bl.trans al)⟩
  by_cases smallList : (s.readReg64 .x12).toNat ≤ 0xf7
  · simpa [prefixedPC,short,string,smallList,Nat.not_lt_of_ge smallList] using lists
  · simpa [prefixedPC,short,string,smallList,Nat.lt_of_not_ge smallList] using lists

end Rlp.ARM64
