import RlpProofs.ARM64.DecodeStart
import RlpProofs.ARM64.MeasurePath
import RlpProofs.ARM64.RetirementProfile

set_option maxRecDepth 16384

namespace Rlp.ARM64

open Rlp.Baseline (Event Placement)
open Rlp.Layout
open Crypto.ARM64.Imported
open Crypto.Baseline (Authority Region)

private theorem decode_empty_path {P : Addr → Prop} {base : Addr} {s : Arm64.State}
    (pc : s.pc = base) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (read : ∀ off ∈ [8,16], s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true)
    (header : ∀ off ∈ [8,16], ∀ i, i < 8 → P ((s.readReg64 .x0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i))
    (empty : s.mem.read64 (s.readReg64 .x0 + 16) = 0) :
    ∃ out trace, ProtectedPath P base (s.readReg64 .x30) s trace out ∧ trace.length = 6 ∧ trace = startEvents base s.sp (s.readReg64 .x0) ++ decodeStraight (base+0x204) s.sp 2 ∧
      out.status = .Running ∧ out.pc = s.readReg64 .x30 ∧ out.readReg64 .x0 = 2 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ nonvolatile out = nonvolatile s ∧ out.vregs = s.vregs := by
  obtain ⟨mid,first,pre,length,shape,branch,start⟩ :=
    decode_start (ret := s.readReg64 .x30) pc mapped running code read header
  rw [if_pos empty] at branch
  obtain ⟨out,tail,exit⟩ := DecodeExit.empty.returns branch (start.memory.symm ▸ mapped)
    (start.status.trans running) code
  have path := exit.path
  rw [start.link] at path
  exact ⟨out,first++tail,pre.close path,by simp [length,exit.steps],by rw [shape,exit.events,start.stack]; rfl,exit.status,exit.pc.trans start.link,
    exit.code,exit.memory.trans start.memory,exit.stack.trans start.stack,
    exit.saved.trans start.registers,exit.vectors.trans start.vectors⟩

/-- An empty wire input reaches the original caller in six fetched ARM64
instructions under every schedule preserving its borrowed buffers. -/
theorem decode_empty_scheduled_frame {encoded items : Region} {offset : Nat} {bytes : ByteArray}
    {p : Placement} {authority : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items offset bytes) p authority s)
    (empty : bytes.size = 0) {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserves : Crypto.Baseline.Preserves (p.footprint (.decode encoded items offset bytes)) external) :
    ∃ out trace, target.run p authority external (Call.decode encoded items offset bytes).instructionBound s =
      some (out,trace) ∧ trace.length = 6 ∧ trace = startEvents p.code.base s.sp encoded.base ++ decodeStraight (p.code.base+0x204) s.sp 2 ∧ target.timing s trace ∧ target.returned p s out ∧
      (Call.decode encoded items offset bytes).resultAt (machineMemory out) (target.status out) ∧
      (∀ a, p.footprint (.decode encoded items offset bytes) a → out.mem.cells a = s.mem.cells a) ∧
      (external = (fun _ m => m) → out.mem = s.mem) := by
  obtain ⟨_, ⟨layout,_⟩, valid, _, native⟩ := entry
  obtain ⟨sized,lower,_,fit,_,count⟩ := layout.1
  obtain ⟨regionValid,_,_,_⟩ := sized
  have headerValid : (Region.mk encoded.base 24).Valid := by
    unfold Region.Valid at regionValid ⊢
    change encoded.base.toNat + 24 ≤ 2^64
    omega
  let P := p.footprint (.decode encoded items offset bytes)
  have borrowedCode : CodeProtected P p.code.base := by
    intro off hi
    exact ⟨p.code,by simp,caller_region_contains_offset p.code valid.1 off (by rw [native.codeSize]; exact hi)⟩
  have arg : s.readReg64 .x0 = encoded.base := native.arguments ⟨0,by simp [Call.argumentPointers]⟩
  have zero : s.mem.read64 (s.readReg64 .x0+16) = 0 := by
    rw [arg]
    simpa [empty] using read_word_at (state := s) count
  have read (off : Nat) (member : off ∈ [8,16]) : s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true := by
    have fitHeader : off+8 ≤ 24 := by simp at member; omega
    rw [arg]
    apply caller_region_read _ (Region.mk encoded.base 24) headerValid _ off 8 fitHeader
    intro addr inside
    exact native.readable addr (valid.2.2.2.2.2.2.2.1 addr (.inl (.inl inside)))
  have protectedInput (off : Nat) (member : off ∈ [8,16]) (i : Nat) (hi : i < 8) :
      P ((s.readReg64 .x0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
    simp at member
    rw [arg, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨encoded, by simp [Call.inputs], caller_region_contains_offset encoded regionValid _ (by omega)⟩
  have start : s.pc = p.code.base := by
    simpa [nativeEntry,Rlp.Baseline.function,Rlp.ARM64.Entry.address,Rlp.ARM64.Entry.offset] using native.pc
  obtain ⟨serial,trace,path,len,shape,live,endPC,code,mem,sp,saved,vec⟩ :=
    decode_empty_path start native.loaded native.status borrowedCode read protectedInput zero
  rw [native.savedLink] at path endPC
  have budget : trace.length ≤ (Call.decode encoded items offset bytes).instructionBound := by
    simp [len,Call.instructionBound,empty]
  obtain ⟨out,run,cpu,cells⟩ := path.scheduled preserves 0 _ budget s rfl (fun _ _ => rfl)
  have regs := locality_state_of_CPU serial out cpu
  refine ⟨out,trace,run,len,by simpa only [arg] using shape,path.linked_timing native.loaded,?_,?_,?_,?_⟩
  · change returned p s out
    rw [regs]
    exact ⟨live,endPC,sp,saved,vec⟩
  · change (Call.decode encoded items offset bytes).resultAt (machineMemory out) (out.readReg64 .x0).toNat
    rw [regs]
    simp [Call.resultAt,Rlp.Reference.rlp_decode,empty,code] <;> rfl
  · intro a inside
    rw [← cells a inside,mem]

  · rintro rfl
    have same : out = serial := congrArg Prod.fst (Option.some.inj
      (run.symm.trans (path.identity 0 _ budget)))
    exact same ▸ mem

theorem decode_empty_scheduled {encoded items : Region} {offset : Nat} {bytes : ByteArray}
    {p : Placement} {authority : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items offset bytes) p authority s)
    (empty : bytes.size = 0) {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserves : Crypto.Baseline.Preserves (p.footprint (.decode encoded items offset bytes)) external) :
    ∃ out trace, target.run p authority external (Call.decode encoded items offset bytes).instructionBound s =
      some (out,trace) ∧ trace.length = 6 ∧ target.returned p s out ∧
      (Call.decode encoded items offset bytes).resultAt (machineMemory out) (target.status out) ∧
      ∀ a, p.footprint (.decode encoded items offset bytes) a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨out,tr,run,len,_,_,abi,value,stable,_⟩ := decode_empty_scheduled_frame entry empty preserves
  exact ⟨out,tr,run,len,abi,value,stable⟩

end Rlp.ARM64
