import RlpProofs.ARM64.DecodeClassify
import RlpProofs.ARM64.DecodeLongHeader

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Region)

set_option maxRecDepth 16384

private theorem prefix_geometry (b : UInt8) (tagged : ¬b < 0x80) :
    if prefixTag b ≤ 55 then
      prefixedPC b.toNat = shortEntry (prefixKind b) ∧ b.toNat = shortBias (prefixKind b)+prefixTag b
    else prefixedPC b.toNat = longEntry (prefixKind b) ∧
      b.toNat = longBias (prefixKind b)+(prefixTag b-55) ∧ 0 < prefixTag b-55 ∧ prefixTag b-55 ≤ 8 := by
  have size : b.toNat < 256 := b.toBitVec.isLt
  have high : ¬b.toNat < 128 := tagged
  by_cases string : b < 0xc0
  · have hs : b.toNat < 192 := string
    simp only [prefixKind,prefixTag,if_pos string]
    by_cases short : b.toNat-128 ≤ 55
    · simp [short,prefixedPC,shortEntry,shortBias,show b.toNat ≤ 0xb7 by omega]; omega
    · simp [short,prefixedPC,longEntry,longBias,show ¬b.toNat ≤ 0xb7 by omega,show b.toNat ≤ 0xbf by omega]; omega
  · have hs : ¬b.toNat < 192 := string
    simp only [prefixKind,prefixTag,if_neg string]
    by_cases short : b.toNat-192 ≤ 55
    · simp [short,prefixedPC,shortEntry,shortBias,show ¬b.toNat ≤ 0xb7 by omega,show ¬b.toNat ≤ 0xbf by omega,
        show b.toNat ≤ 0xf7 by omega]; omega
    · simp [short,prefixedPC,longEntry,longBias,show ¬b.toNat ≤ 0xb7 by omega,show ¬b.toNat ≤ 0xbf by omega,
        show ¬b.toNat ≤ 0xf7 by omega]; omega

def prefixEvents (base sp source : Addr) (input : ByteArray) (pos limit : Nat) (root : Bool)
    (tag : UInt8) (bound : limit ≤ input.size) :=
  classifyEvents base sp tag.toNat ++ (if prefixTag tag ≤ 55 then
    shortHeaderEvents base sp source input pos limit (prefixKind tag) (prefixTag tag) root
  else longHeaderEvents base sp source input pos limit (prefixKind tag) (prefixTag tag-55) root bound)

/-- Every nonliteral byte selects a real header path whose exit and record
fields agree with the reference, at the root or within a list. -/
theorem decode_prefix_header {P : Addr → Prop} {base ret source : Addr} {s : Arm64.State}
    {items : Region} {input : ByteArray} {pos limit : Nat} (here : pos < limit) (bound : limit ≤ input.size)
    (root : Bool) (tagged : ¬input[pos]'(by omega) < 0x80) (arena : DecodeArena P s.mem source input items)
    (pc : s.pc = base+0x64) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (wire : s.readReg64 .x2 = source) (cursor : s.readReg64 .x7 = BitVec.ofNat 64 pos)
    (remain : (s.readReg64 .x11).toNat = limit-pos) (isRoot : s.readReg64 .x10 ≠ 0 ↔ root = true)
    (byte : s.readReg64 .x12 = BitVec.ofNat 64 input[pos].toNat) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 72 ∧
      trace = prefixEvents base s.sp source input pos limit root input[pos] bound ∧
      DecodedHead base t (headerResult (readHeader input pos limit here bound root)) ∧ HeaderPreserved s t := by
  let first := input[pos]'(by omega)
  obtain ⟨a,tr1,p1,l1,classification,pc1,ar,am,asp,av,al⟩ := decode_classify (ret := ret) pc mapped live code
  have readA (r : BitVec 5) : a.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by simp [Arm64.State.readReg64,ar]
  have A := HeaderPreserved.of_regs ar am al asp av
  have byteA : a.readReg64 .x12 = BitVec.ofNat 64 first.toNat := (readA 12).trans byte
  have s12 : (s.readReg64 .x12).toNat = first.toNat := by
    have same : s.readReg64 .x12 = BitVec.ofNat 64 first.toNat := byte
    rw [same]; exact Nat.mod_eq_of_lt (by have h : first.toNat < 256 := first.toBitVec.isLt; omega)
  rw [s12] at pc1 classification
  have geometry := prefix_geometry first tagged
  have rest : (a.readReg64 .x11).toNat = limit-pos := (congrArg BitVec.toNat (readA 11)).trans remain
  have aRoot : a.readReg64 .x10 ≠ 0 ↔ root = true := by
    rw [show a.readReg64 .x10 = s.readReg64 .x10 from readA 10]; exact isRoot
  by_cases short : prefixTag first ≤ 55
  · rw [if_pos short] at geometry
    have tag : a.readReg64 .x12 = BitVec.ofNat 64 (shortBias (prefixKind first)+prefixTag first) :=
      byteA.trans (congrArg (BitVec.ofNat 64) geometry.2)
    rw [geometry.1] at pc1
    obtain ⟨t,body,path,n,shape,head,T⟩ := decode_short_header (ret := ret) here bound (prefixKind first)
      (prefixTag first) root short tagged rfl rfl (am.symm ▸ arena) pc1 (am.symm ▸ mapped) (al.trans live) code
      ((readA 2).trans wire) ((readA 7).trans cursor) rest aRoot tag
    exact ⟨t,_,p1.append path,by simp; omega,by change _ = prefixEvents _ _ _ _ _ _ _ first _; simp [prefixEvents,short,classification,shape,asp],head,A.trans T⟩
  · rw [if_neg short] at geometry
    have tag : a.readReg64 .x12 = BitVec.ofNat 64 (longBias (prefixKind first)+(prefixTag first-55)) :=
      byteA.trans (congrArg (BitVec.ofNat 64) geometry.2.1)
    rw [geometry.1] at pc1
    obtain ⟨t,body,path,n,shape,head,T⟩ := decode_long_header (ret := ret) here bound (prefixKind first)
      (prefixTag first-55) root geometry.2.2.1 geometry.2.2.2 tagged rfl rfl (am.symm ▸ arena) pc1 (am.symm ▸ mapped)
      (al.trans live) code ((readA 2).trans wire) ((readA 7).trans cursor) rest aRoot tag
    exact ⟨t,_,p1.append path,by simp; omega,by change _ = prefixEvents _ _ _ _ _ _ _ first _; simp [prefixEvents,short,classification,shape,asp],head,A.trans T⟩

end Rlp.ARM64
