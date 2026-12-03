import RlpProofs.ARM64.DecodePrefixHeader
import RlpProofs.ARM64.DecodeLiteralHeader
import RlpProofs.ARM64.DecodeDispatch

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Region)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def headerEvents (base sp source : Addr) (input : ByteArray) (pos limit : Nat) (root : Bool)
    (tag : UInt8) (bound : limit ≤ input.size) :=
  [measureEvent (base+0x38) sp,measureEvent (base+0x3c) sp [source+BitVec.ofNat 64 pos],
   measureEvent (base+0x40) sp,measureEvent (base+0x44) sp] ++
    (if tag < 0x80 then literalEvents base sp root pos limit else prefixEvents base sp source input pos limit root tag bound)

/-- The fetched AArch64 decoder reaches precisely the strict reference header
outcome from any in-bounds cursor in a root or nested list. This includes
all 256 possible prefix bytes and every length-field value. -/
theorem decode_header {P : Addr → Prop} {base ret source : Addr} {s : Arm64.State}
    {items : Region} {input : ByteArray} {pos limit : Nat} (here : pos < limit) (bound : limit ≤ input.size)
    (size : input.size < 2^64) (root : Bool) (arena : DecodeArena P s.mem source input items)
    (pc : s.pc = base+0x38) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (wire : s.readReg64 .x2 = source) (cursor : s.readReg64 .x7 = BitVec.ofNat 64 pos)
    (stop : s.readReg64 .x8 = BitVec.ofNat 64 limit) (isRoot : s.readReg64 .x10 ≠ 0 ↔ root = true) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 76 ∧
      trace = headerEvents base s.sp source input pos limit root input[pos] bound ∧
      DecodedHead base t (headerResult (readHeader input pos limit here bound root)) ∧ HeaderPreserved s t := by
  have hpos : pos < input.size := by omega
  have addr : s.readReg64 .x2+s.readReg64 .x7 = source+BitVec.ofNat 64 pos := by rw [wire,cursor]
  obtain ⟨a,dispatch,pc1,left,byte,am,al,asp,av,_,keep⟩ := decode_dispatch (ret := ret) pc mapped live code
    (addr.symm ▸ arena.wireOwned pos hpos) (addr.symm ▸ arena.wireRead pos hpos)
  have first : s.mem.read8 (s.readReg64 .x2+s.readReg64 .x7) = input[pos].toBitVec := by
    rw [addr]; simpa using arena.wire ⟨pos,hpos⟩
  have A : HeaderPreserved s a := ⟨fun r h => keep r (by simp at h ⊢; tauto),am,al.trans live.symm,asp,av⟩
  have a7 : a.readReg64 .x7 = BitVec.ofNat 64 pos := (keep 7 (by decide)).trans cursor
  have aRoot : a.readReg64 .x10 ≠ 0 ↔ root = true := by
    rw [show a.readReg64 .x10 = s.readReg64 .x10 from keep 10 (by decide)]; exact isRoot
  have a11 : (a.readReg64 .x11).toNat = limit-pos := by
    rw [left,stop,cursor,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pos < 2^64),Nat.mod_eq_of_lt (by omega : limit < 2^64)]
    rw [show 2^64-pos+limit = 2^64+(limit-pos) by omega]
    simp <;> omega
  rw [first] at pc1 byte
  by_cases low : input[pos] < 0x80
  · have hit : input[pos].toBitVec.toNat < 128 := low
    rw [if_pos hit] at pc1
    obtain ⟨t,tail,path,count,tshape,head,T⟩ := decode_literal_header (ret := ret) input here bound root low
      pc1 (am.symm ▸ mapped) al code a7 a11 aRoot
    exact ⟨t,_,dispatch.append path,by simp; omega,by simp [headerEvents,low,tshape,asp,addr],head,A.trans T⟩
  · have skip : ¬input[pos].toBitVec.toNat < 128 := low
    rw [if_neg skip] at pc1
    have a12 : a.readReg64 .x12 = BitVec.ofNat 64 input[pos].toNat := by
      rw [byte]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]; rfl
    obtain ⟨t,tail,path,count,tshape,head,T⟩ := decode_prefix_header (ret := ret) here bound root low
      (am.symm ▸ arena) pc1 (am.symm ▸ mapped) al code ((keep 2 (by decide)).trans wire) a7 a11 aRoot a12
    exact ⟨t,_,dispatch.append path,by simp; omega,by simp [headerEvents,low,tshape,asp,addr],head,A.trans T⟩

end Rlp.ARM64
