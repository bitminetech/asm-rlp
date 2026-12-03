import RlpProofs.ARM64.DecodeStart
import RlpProofs.ARM64.DecodeSetup

set_option maxRecDepth 16384

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region Authority)
open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)

private def firstRecord : Arm64.Instr := .addSubImm .W64 .ADD .x4 .x1 24 false
private def readSize : Arm64.Instr := .ldr .W64 .X64 false .x5 (.Offset .x1 0)

private theorem tables {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x10) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (read : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (own : ∀ i, i < 8 → P (s.readReg64 .x1 + BitVec.ofNat 64 i)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 2 ∧ trace = tableStartEvents base s.sp (s.readReg64 .x1) ∧
      t.pc = base+0x18 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.vregs = s.vregs ∧ nonvolatile t = nonvolatile s ∧
      t.readReg64 .x4 = s.readReg64 .x1 + 24 ∧ t.readReg64 .x5 = s.mem.read64 (s.readReg64 .x1) ∧
      t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .x3 = s.readReg64 .x3 := by
  let a := (s.writeReg64 .x4 (s.readReg64 .x1 + 24)).advancePC
  let t := readWordResult a 5 1 0
  have first := step_loaded (state := s) (base := base) (offset := 0x10)
    (by decide) (by decide +kernel : imageInstruction 0x10 = some firstRecord) pc mapped live
  have sa : Arm64.Step (program base) s a := by
    simpa [a,firstRecord,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,Arm64.State.readReg,Arm64.State.writeReg,unsigned_add_result] using first
  have apc : a.pc = base+BitVec.ofNat 64 0x14 := by simp [a,pc,BitVec.add_assoc]
  have arg : a.readReg64 .x1 = s.readReg64 .x1 := by simp [a,Arm64.Reg.x1,Arm64.Reg.x4]
  have atStep : Arm64.Step (program base) a t := readWord_step (by decide)
    (by decide +kernel : imageInstruction 0x14 = some readSize) apc mapped live (by simpa [arg] using read)
  have one := ProtectedRetirement.of_step (s := s) (t := a) (by decide) (by decide +kernel : imageInstruction 0x10 = some firstRecord)
    pc mapped live live sa rfl (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses,dataAccesses,firstRecord])
  have two := ProtectedRetirement.of_step (s := a) (t := t) (by decide) (by decide +kernel : imageInstruction 0x14 = some readSize)
    apc mapped live live atStep rfl (fetch_protected code (by decide) apc) (by
      simpa [ProtectedAccesses,dataAccesses,readSize,Arm64.evalAddrMode,Arm64.MemWidth.bytes,arg] using own)
  have path : ProtectedPrefix P base ret s _ t := .next one rfl (.next two rfl (.empty _))
  refine ⟨t,_,path,rfl,?_,?_,live,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · change [measureEvent s.pc s.sp,measureEvent a.pc s.sp (measureByteRange (a.readReg64 .x1+0) 8)] = _
    simp [tableStartEvents,pc,a,arg,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [t,a,readWordResult,pc,BitVec.add_assoc,
    Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3,Arm64.Reg.x4,Arm64.Reg.x5]

/-- Initial loop invariant established by the fourteen fetched instructions on
a nonempty input. The caller provides the independently accessible extents. -/
theorem decode_nonempty_entry {encoded items : Region} {off : Nat} {bytes : ByteArray}
    {p : Placement} {auth : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s)
    (nonempty : 0 < bytes.size) :
    ∃ t trace, ProtectedPrefix (p.footprint (.decode encoded items off bytes)) p.code.base p.returnAddress
      s trace t ∧ trace.length = 14 ∧ trace = entryEvents p.code.base s.sp encoded.base items.base ∧ t.pc = p.code.base+0x38 ∧ t.status = .Running ∧
      t.readReg64 .x1 = items.base ∧ t.readReg64 .x2 = encoded.base + BitVec.ofNat 64 off ∧
      t.readReg64 .x3 = BitVec.ofNat 64 bytes.size ∧ t.readReg64 .x4 = items.base+24 ∧
      (t.readReg64 .x5).toNat = recordsThatFit items.bytes ∧ t.readReg64 .x6 = 0 ∧
      t.readReg64 .x7 = 0 ∧ t.readReg64 .x8 = BitVec.ofNat 64 bytes.size ∧
      t.readReg64 .x9 = -1 ∧ t.readReg64 .x10 = 1 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      nonvolatile t = nonvolatile s ∧ t.vregs = s.vregs := by
  obtain ⟨_, ⟨inputLayout,outputSize⟩,place,_,native⟩ := entry
  obtain ⟨sized,lower,_,fits,offsetWord,countWord⟩ := inputLayout.1
  obtain ⟨regionValid,_,_,_⟩ := sized
  obtain ⟨itemsValid,_,eight,sizeWord⟩ := outputSize
  have arg0 : s.readReg64 .x0 = encoded.base := native.arguments ⟨0,by simp [Call.argumentPointers]⟩
  have arg1 : s.readReg64 .x1 = items.base := native.arguments ⟨1,by simp [Call.argumentPointers]⟩
  let P := p.footprint (.decode encoded items off bytes)
  have code : CodeProtected P p.code.base := fun i hi =>
    ⟨p.code,by simp, caller_region_contains_offset p.code place.1 i (by rw [native.codeSize]; exact hi)⟩
  have headerValid : (Region.mk encoded.base 24).Valid := by
    unfold Region.Valid at regionValid ⊢
    change encoded.base.toNat + 24 ≤ 2^64
    omega
  have read (i : Nat) (member : i ∈ [8,16]) :
      s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 i) 8 = true := by
    have fitHeader : i+8 ≤ 24 := by simp at member; omega
    rw [arg0]
    apply caller_region_read _ (Region.mk encoded.base 24) headerValid _ i 8 fitHeader
    intro a inside
    exact native.readable a (place.2.2.2.2.2.2.2.1 a (.inl (.inl inside)))
  have own (i : Nat) (member : i ∈ [8,16]) (j : Nat) (hi : j < 8) :
      P ((s.readReg64 .x0 + BitVec.ofNat 64 i) + BitVec.ofNat 64 j) := by
    simp at member
    rw [arg0,BitVec.add_assoc,←BitVec.ofNat_add]
    exact ⟨encoded,by simp [Call.inputs], caller_region_contains_offset _ regionValid _ (by omega)⟩
  have entryPC : s.pc = p.code.base := by
    simpa [nativeEntry,Rlp.Baseline.function,Entry.address,Entry.offset] using native.pc
  obtain ⟨a,first,pathA,lenA,shapeA,branch,A⟩ := decode_start (P := P) (ret := p.returnAddress)
    entryPC native.loaded native.status code read own
  have count : s.mem.read64 (s.readReg64 .x0+16) = BitVec.ofNat 64 bytes.size := by
    rw [arg0]; exact read_word_at countWord
  have nz : s.mem.read64 (s.readReg64 .x0+16) ≠ 0 := by
    rw [count]
    intro eq
    have := congrArg BitVec.toNat eq
    change bytes.size % (2^64) = 0 at this
    rw [Nat.mod_eq_of_lt (show bytes.size < 2^64 from countWord.1)] at this
    omega
  rw [if_neg nz] at branch
  have hvalid : (Region.mk items.base 8).Valid := by
    unfold Region.Valid at itemsValid ⊢
    change items.base.toNat + 8 ≤ 2^64
    omega
  have outRead : s.mem.canRead items.base 8 = true := by
    rw [← BitVec.add_zero items.base]
    apply caller_region_read _ (Region.mk items.base 8) hvalid _ 0 8 (by change 0+8 ≤ 8; decide)
    exact fun addr inside => native.readable addr (place.2.2.2.2.2.2.2.1 addr (.inr (.inl inside)))
  have itemsPtr := A.items.trans arg1
  obtain ⟨b,second,pathB,lenB,shapeB,bpc,blive,bmem,bsp,bvec,breg,btable,bcap,bi,bd,bc⟩ :=
    tables (P := P) (ret := p.returnAddress) branch (A.memory.symm ▸ native.loaded)
      (A.status.trans native.status) code (by rwa [A.memory,itemsPtr]) (by
        intro i hi
        rw [itemsPtr]
        exact ⟨items,by simp [Call.mutableRegions,Call.inputs],caller_region_contains_offset items itemsValid i (by omega)⟩)
  obtain ⟨t,last,pathC,lenC,shapeC,mem,live,pc,C⟩ := decode_initialize (ret := p.returnAddress) bpc
    ((bmem.trans A.memory).symm ▸ native.loaded) blive code
  have bytesAt := A.size.trans count
  have cap : (b.readReg64 .x5).toNat = items.bytes := by
    rw [bcap,A.memory,itemsPtr,←BitVec.add_zero items.base,read_word_at sizeWord,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show items.bytes < 2^64 from sizeWord.1)]
  refine ⟨t,_,(pathA.append pathB).append pathC,by simp [lenA,lenB,lenC],by simp [entryEvents,shapeA,shapeB,shapeC,arg0,itemsPtr,bsp,A.stack],pc,live,
    C.output.trans (bi.trans itemsPtr),?_,C.bytes.trans (bc.trans bytesAt),?_,?_,C.records,
    C.cursor,C.limit.trans (bc.trans bytesAt),C.parent,C.root,mem.trans (bmem.trans A.memory),
    C.stack.trans (bsp.trans A.stack),C.registers.trans (breg.trans A.registers),
    C.vectors.trans (bvec.trans A.vectors)⟩
  · rw [C.input,bd,A.encoded,arg0]
    exact congrArg (encoded.base + ·) (read_word_at offsetWord)
  · rw [C.table,btable,itemsPtr]
  · rw [C.slots,cap]

end Rlp.ARM64
