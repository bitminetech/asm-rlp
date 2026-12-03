import RlpProofs.ARM64.DecodeShortHeader
import RlpProofs.ARM64.DecodeLiteral

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384

theorem decode_literal_header {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (input : ByteArray) {pos limit : Nat} (here : pos < limit) (bound : limit ≤ input.size) (root : Bool)
    (low : input[pos]'(by omega) < 0x80)
    (pc : s.pc = base+0x48) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (cursor : s.readReg64 .x7 = BitVec.ofNat 64 pos) (rem : (s.readReg64 .x11).toNat = limit-pos)
    (isRoot : s.readReg64 .x10 ≠ 0 ↔ root = true) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 7 ∧ trace = literalEvents base s.sp root pos limit ∧
      DecodedHead base t (headerResult (readHeader input pos limit here bound root)) ∧ HeaderPreserved s t := by
  have gt : s.readReg64 .x11 ≠ 1 ↔ pos+1 ≠ limit := by
    constructor
    · intro notOne equal
      apply notOne
      apply BitVec.eq_of_toNat_eq
      change (s.readReg64 .x11).toNat = 1
      omega
    · intro notEnd one
      have n := congrArg BitVec.toNat one
      change (s.readReg64 .x11).toNat = 1 at n
      omega
  obtain ⟨u,initial,path1,l1,shape1,branch,ur,um,ul,us,uv⟩ := literal_guard (ret := ret) pc mapped live code
  have flag : (s.readReg64 .x10 != 0) = root := by simpa using (Bool.eq_iff_iff.mpr (by simpa using isRoot))
  rw [flag] at shape1
  have U := HeaderPreserved.of_regs ur um ul us uv
  simp only [isRoot,gt] at branch
  simp only [readHeader,low,if_true]
  by_cases extra : root = true ∧ pos+1 ≠ limit
  · rw [if_pos extra] at branch
    have reject : (root && pos+1 != limit) = true := by simp [extra.1,extra.2]
    rw [if_pos reject]
    exact ⟨u,initial,path1,by omega,by simpa [literalEvents,reject] using shape1,branch,U⟩
  rw [if_neg extra] at branch
  have good : ¬(root && pos+1 != limit) = true := by simpa using extra
  rw [if_neg good]
  obtain ⟨t,body,path2,l2,shape2,slot,V⟩ := literal_payload (ret := ret) branch (um.symm ▸ mapped) (ul.trans live) code
  have u7 : u.readReg64 .x7 = BitVec.ofNat 64 pos := (U.registers 7 (by decide)).trans cursor
  refine ⟨t,_,path1.append path2,by simp; omega,by simp [literalEvents,good,shape1,shape2,us],⟨slot,V.length,V.start.trans u7,?_⟩,
    U.trans ⟨fun r h => V.saved r (by simp at h ⊢; tauto),V.memory,V.running,V.stack,V.vectors⟩⟩
  intro _
  rw [V.finish,u7,BitVec.ofNat_add]; rfl

end Rlp.ARM64
