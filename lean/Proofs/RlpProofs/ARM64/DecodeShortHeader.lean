import RlpProofs.DecodeHeaderResult
import RlpProofs.ARM64.DecodeShortGuard
import RlpProofs.ARM64.DecodeShortSingleton
import RlpProofs.ARM64.DecodeShortPayload
import RlpProofs.ARM64.DecodeArena

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Region)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def errorOffset : HeaderError → Nat
  | .truncated => 0x214 | .negativeLength => 0x224 | .trailingBytes => 0x21c | .nonCanonical => 0x22c

/-- Record registers ready for either native emitter, or the precise ABI
error epilogue identified by the strict reference. -/
def DecodedHead (base : Addr) (s : Arm64.State) : HeaderResult → Prop
  | .error e => s.pc = base+BitVec.ofNat 64 (errorOffset e)
  | .item k off len => s.pc = base+BitVec.ofNat 64 (slotGuardAt k) ∧
    s.readReg64 .x13 = BitVec.ofNat 64 len ∧ s.readReg64 .x15 = BitVec.ofNat 64 off ∧
    (k = .bytes → s.readReg64 .x16 = BitVec.ofNat 64 (off+len))

structure HeaderPreserved (s t : Arm64.State) : Prop where
  registers : ∀ r : BitVec 5, r ∉ [0,11,12,13,14,15,16,17] →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memory : t.mem = s.mem
  runtime : t.status = s.status
  stack : t.sp = s.sp
  vectors : t.vregs = s.vregs

theorem HeaderPreserved.trans {s t u} (a : HeaderPreserved s t) (b : HeaderPreserved t u) : HeaderPreserved s u :=
  ⟨fun r h => (b.registers r h).trans (a.registers r h),b.memory.trans a.memory,b.runtime.trans a.runtime,
   b.stack.trans a.stack,b.vectors.trans a.vectors⟩

theorem HeaderPreserved.of_regs {s t : Arm64.State} (regs : t.regs = s.regs) (memory : t.mem = s.mem)
    (running : t.status = s.status) (sp : t.sp = s.sp) (vectors : t.vregs = s.vregs) : HeaderPreserved s t :=
  ⟨fun r _ => by simp [Arm64.State.readReg64,regs],memory,running,sp,vectors⟩

private theorem short_payload_result {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (k : Kind) (pos n : Nat) (cursor : s.readReg64 .x7 = BitVec.ofNat 64 pos)
    (len : s.readReg64 .x13 = BitVec.ofNat 64 n) (pc : s.pc = base+BitVec.ofNat 64 (shortDataAt k))
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 3 ∧
      trace = decodeStraight (base+BitVec.ofNat 64 (shortDataAt k)) s.sp (if k = .bytes then 3 else 2) ∧
      DecodedHead base t (.item k (pos+1) n) ∧ HeaderPreserved s t := by
  obtain ⟨t,tr,path,small,shape,pc',start,finish,keep,m,l,sp,v⟩ := decode_short_payload (ret := ret) k pc mapped live code
  refine ⟨t,tr,path,small,by rwa [pc] at shape,⟨pc',(keep 13 (by decide) (by decide)).trans len,?_,?_⟩,
    ⟨fun r h => keep r (by simp at h; tauto) (by simp at h; tauto),m,l,sp,v⟩⟩
  · rw [start,cursor,BitVec.ofNat_add]; rfl
  · intro bytes
    rw [finish bytes,cursor,len,BitVec.ofNat_add,BitVec.ofNat_add]; rfl

def shortHeaderEvents (base sp source : Addr) (input : ByteArray) (pos limit : Nat) (k : Kind) (n : Nat) (root : Bool) :=
  let guard := shortGuardEvents (base+BitVec.ofNat 64 (shortEntry k)) sp root n (limit-pos)
  if limit-pos ≤ n then guard else if root = true ∧ n+1 < limit-pos then guard else
    let body := decodeStraight (base+BitVec.ofNat 64 (shortDataAt k)) sp (if k = .bytes then 3 else 2)
    match k with
    | .list => guard ++ body
    | .bytes =>
      let leadingEvents := guard ++ singletonEvents base sp (source+BitVec.ofNat 64 (pos+1)) (n == 1)
      if n = 1 ∧ input[pos+1]! < 0x80 then leadingEvents else leadingEvents ++ body

theorem decode_short_header {P : Addr → Prop} {base ret source : Addr} {s : Arm64.State}
    {items : Region} {input : ByteArray} {pos limit : Nat} (here : pos < limit) (bound : limit ≤ input.size)
    (k : Kind) (n : Nat) (root : Bool) (small : n ≤ 55)
    (prefixed : ¬input[pos]'(by omega) < 0x80) (kind : prefixKind input[pos] = k) (tag : prefixTag input[pos] = n)
    (arena : DecodeArena P s.mem source input items) (pc : s.pc = base+BitVec.ofNat 64 (shortEntry k))
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base)
    (wire : s.readReg64 .x2 = source) (cursor : s.readReg64 .x7 = BitVec.ofNat 64 pos)
    (remaining : (s.readReg64 .x11).toNat = limit-pos) (isRoot : s.readReg64 .x10 ≠ 0 ↔ root = true)
    (prefixValue : s.readReg64 .x12 = BitVec.ofNat 64 (shortBias k+n)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 16 ∧ trace = shortHeaderEvents base s.sp source input pos limit k n root ∧
      DecodedHead base t (headerResult (readHeader input pos limit here bound root)) ∧ HeaderPreserved s t := by
  rw [read_short_header input here bound root k n prefixed kind tag small]
  obtain ⟨u,tr,path,length,guardShape,branch,ulen,unchanged,um,ul,us,uv⟩ :=
    decode_short_extent (ret := ret) k small prefixValue pc mapped live code
  have preserved : HeaderPreserved s u := ⟨fun r h => unchanged r (by simp at h; tauto) (by simp at h; tauto),
    um,ul,us,uv⟩
  have publicRoot : (s.readReg64 .x10 != 0) = root := Bool.eq_iff_iff.mpr (by simpa using isRoot)
  rw [pc,remaining,publicRoot] at guardShape
  simp only [remaining,isRoot] at branch
  by_cases chopped : limit-pos ≤ n
  · rw [if_pos chopped] at branch ⊢
    exact ⟨u,tr,path,by omega,by simpa [shortHeaderEvents,chopped] using guardShape,branch,preserved⟩
  rw [if_neg chopped] at branch ⊢
  by_cases trailing : root = true ∧ n+1 < limit-pos
  · rw [if_pos trailing] at branch ⊢
    exact ⟨u,tr,path,by omega,by simpa [shortHeaderEvents,chopped,trailing] using guardShape,branch,preserved⟩
  rw [if_neg trailing] at branch ⊢
  have u7 : u.readReg64 .x7 = BitVec.ofNat 64 pos := (unchanged 7 (by decide) (by decide)).trans cursor
  have tail (v : Arm64.State) (prefixTrace) (prefixPath : ProtectedPrefix P base ret s prefixTrace v)
      (count : prefixTrace.length ≤ 13) (values : HeaderPreserved s v)
      (cur : v.readReg64 .x7 = BitVec.ofNat 64 pos) (len : v.readReg64 .x13 = BitVec.ofNat 64 n)
      (loc : v.pc = base+BitVec.ofNat 64 (shortDataAt k)) :
      ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 16 ∧ trace = prefixTrace ++ decodeStraight (base+BitVec.ofNat 64 (shortDataAt k)) s.sp (if k = .bytes then 3 else 2) ∧
        DecodedHead base t (.item k (pos+1) n) ∧ HeaderPreserved s t := by
    obtain ⟨t,tr',p',b',tailShape,head,keep⟩ := short_payload_result (ret := ret) k pos n cur len loc
      (values.memory.symm ▸ mapped) (values.runtime.trans live) code
    exact ⟨t,_,prefixPath.append p',by simp; omega,by rw [tailShape,values.stack],head,
      ⟨fun r h => (keep.registers r h).trans (values.registers r h),keep.memory.trans values.memory,
       keep.runtime.trans values.runtime,keep.stack.trans values.stack,keep.vectors.trans values.vectors⟩⟩
  cases k with
  | list =>
    simp only [reduceCtorEq,false_and,if_false]
    simpa only [shortHeaderEvents,if_neg chopped,if_neg trailing,guardShape] using
      tail u tr path (by omega) preserved u7 ulen branch
  | bytes =>
    have u2 : u.readReg64 .x2 = source := (unchanged 2 (by decide) (by decide)).trans wire
    have addr : u.readReg64 .x2+(u.readReg64 .x7+1) = source+BitVec.ofNat 64 (pos+1) := by
      rw [u2,u7,BitVec.ofNat_add]; rfl
    have iffOne : u.readReg64 .x13 = 1 ↔ n = 1 := by
      rw [ulen]
      constructor
      · intro one
        have h := congrArg BitVec.toNat one
        change n % (2^64) = 1 at h
        rwa [Nat.mod_eq_of_lt (by omega)] at h
      · rintro rfl; rfl
    have access := fun (one : u.readReg64 .x13 = 1) => by
      have val := iffOne.mp one
      have inside : pos+1 < input.size := by omega
      exact And.intro (arena.wireRead (pos+1) inside) (arena.wireOwned (pos+1) inside)
    have startPC : u.pc = base+0x88 := branch
    obtain ⟨v,tr',canon,len',singletonShape,next,vr,vm,vs,vv,vl⟩ := decode_short_singleton (ret := ret) startPC
      (um.symm ▸ mapped) (ul.trans live) code (fun h => by rw [um,addr]; exact access h)
    have publicLen : (u.readReg64 .x13 == 1) = (n == 1) := Bool.eq_iff_iff.mpr (by simpa using iffOne)
    rw [addr,us,publicLen] at singletonShape
    have joined := path.append canon
    have total : (tr++tr').length ≤ 13 := by simp; omega
    have kept : HeaderPreserved s v :=
      ⟨fun r h => (vr r (by simp at h; tauto)).trans (preserved.registers r h),
        vm.trans um,vl.trans ul,vs.trans us,vv.trans uv⟩
    have equiv : (u.readReg64 .x13 = 1 ∧ (u.mem.read8 (u.readReg64 .x2+(u.readReg64 .x7+1))).toNat < 128) ↔
        n = 1 ∧ input[pos+1]! < 0x80 := by
      rw [iffOne,addr,um]
      by_cases eq : n = 1
      · have inside : pos+1 < input.size := by omega
        have b := arena.wire ⟨pos+1,inside⟩
        simp only [Nat.zero_add] at b
        rw [b,getElem!_pos input (pos+1) inside]
        rfl
      · simp [eq]
    simp only [equiv] at next
    simp only [true_and]
    by_cases bad : n = 1 ∧ input[pos+1]! < 0x80
    · rw [if_pos bad] at next ⊢
      exact ⟨v,_,joined,by omega,by simp only [shortHeaderEvents,if_neg chopped,if_neg trailing,if_pos bad,guardShape,singletonShape],next,kept⟩
    rw [if_neg bad] at next ⊢
    simpa only [shortHeaderEvents,if_neg chopped,if_neg trailing,if_neg bad,guardShape,singletonShape] using
      tail v _ joined total kept ((vr 7 (by decide)).trans u7) ((vr 13 (by decide)).trans ulen) next

end Rlp.ARM64
