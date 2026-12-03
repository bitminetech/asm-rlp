import RlpProofs.ARM64.DecodeExit

set_option maxRecDepth 16384

namespace Rlp.ARM64

open Rlp.Baseline (Event Placement)
open Rlp.Layout
open Crypto.ARM64.Imported
open Crypto.Baseline (Authority Region)

private def loadOffset : Arm64.Instr := .ldr .W64 .X64 false .x2 (.Offset .x0 8)
private def addOffset : Arm64.Instr := .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0
private def loadCount : Arm64.Instr := .ldr .W64 .X64 false .x3 (.Offset .x0 16)
private def testEmpty : Arm64.Instr := .cbz .W64 false .x3 0x1f8

set_option maxRecDepth 16384 in
private theorem empty_sites : imageInstruction 0 = some loadOffset ∧ imageInstruction 4 = some addOffset ∧
    imageInstruction 8 = some loadCount ∧ imageInstruction 12 = some testEmpty := by decide +kernel

private theorem decode_empty_path {P : Addr → Prop} {base : Addr} {s : Arm64.State}
    (pc : s.pc = base) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (read : ∀ off ∈ [8,16], s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true)
    (header : ∀ off ∈ [8,16], ∀ i, i < 8 → P ((s.readReg64 .x0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i))
    (empty : s.mem.read64 (s.readReg64 .x0 + 16) = 0) :
    ∃ out trace, ProtectedPath P base (s.readReg64 .x30) s trace out ∧ trace.length = 6 ∧
      out.status = .Running ∧ out.pc = s.readReg64 .x30 ∧ out.readReg64 .x0 = 2 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ nonvolatile out = nonvolatile s ∧ out.vregs = s.vregs := by
  let a := readWordResult s 2 0 8
  let b := addWordResult a 2 0 2
  let c := readWordResult b 3 0 16
  let d := c.setPC (base + 0x204)
  have pc0 : s.pc = base + BitVec.ofNat 64 0 := by simp [pc]
  have pa : a.pc = base + BitVec.ofNat 64 4 := by simp [a,readWordResult,pc]
  have pb : b.pc = base + BitVec.ofNat 64 8 := by simp [b,a,addWordResult,readWordResult,pc,BitVec.add_assoc]
  have pc12 : c.pc = base + BitVec.ofNat 64 12 := by simp [c,b,a,addWordResult,readWordResult,pc,BitVec.add_assoc]
  have arg : b.readReg64 .x0 = s.readReg64 .x0 := by simp (config := {decide := true})
    [a,b,readWordResult,addWordResult,Arm64.Reg.x0]
  have ca : c.readReg64 .x3 = 0 := by
    simp (config := {decide := true}) [c,readWordResult,Arm64.Reg.x3]
    change b.mem.read64 (b.readReg64 .x0 + 16) = 0
    rw [arg]
    exact empty
  have stepA : Arm64.Step (program base) s a :=
    readWord_step (by decide) empty_sites.1 pc0 mapped running (read 8 (by simp))
  have stepB : Arm64.Step (program base) a b :=
    addWord_step (by decide) empty_sites.2.1 pa mapped running
  have stepC : Arm64.Step (program base) b c :=
    readWord_step (by decide) empty_sites.2.2.1 pb mapped running
      (show b.mem.canRead (b.readReg64 .x0 + 16) 8 = true by rw [arg]; exact read 16 (by simp))
  have cd := step_loaded (state := c) (base := base) (offset := 12) (by decide) empty_sites.2.2.2 pc12 mapped running
  have stepD : Arm64.Step (program base) c d := by
    simpa [d, testEmpty,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.State.readReg, ca,pc12,
      BitVec.add_assoc] using cd
  have ra := ProtectedRetirement.of_step (s := s) (t := a) (by decide) empty_sites.1 pc0 mapped running running stepA (by rfl)
    (fetch_protected code (by decide) pc0) (by
      intro access mem i hi
      simp [loadOffset,dataAccesses] at mem
      subst access
      exact header 8 (by simp) i hi)
  have rb := ProtectedRetirement.of_step (s := a) (t := b) (by decide) empty_sites.2.1 pa mapped running running stepB (by rfl)
    (fetch_protected code (by decide) pa) (by simp [addOffset,ProtectedAccesses,dataAccesses])
  have rc := ProtectedRetirement.of_step (s := b) (t := c) (by decide) empty_sites.2.2.1 pb mapped running running stepC (by rfl)
    (fetch_protected code (by decide) pb) (by
      intro access mem i hi
      simp [loadCount,dataAccesses] at mem
      subst access
      simpa [Arm64.evalAddrMode,arg] using header 16 (by simp) i hi)
  have rd := ProtectedRetirement.of_step (s := c) (t := d) (by decide) empty_sites.2.2.2 pc12 mapped running running stepD (by rfl)
    (fetch_protected code (by decide) pc12) (by simp [testEmpty,ProtectedAccesses,dataAccesses])
  obtain ⟨out, tailTrace, exit⟩ := DecodeExit.empty.returns (s := d) (base := base) rfl mapped running code
  have link : d.readReg64 .x30 = s.readReg64 .x30 := by
    simp (config := {decide := true}) [d,c,b,a,readWordResult,addWordResult,Arm64.Reg.x30]
  have tail := exit.path
  rw [link] at tail
  have path := ProtectedPath.more ra (by rfl) (.more rb (by rfl) (.more rc (by rfl) (.more rd (by rfl) tail)))
  refine ⟨out,_,path,by simp [exit.steps],exit.status,exit.pc.trans link,exit.code,exit.memory,exit.stack,?_,exit.vectors⟩
  exact exit.saved.trans (by simp (config := {decide := true}) [d,c,b,a,readWordResult,addWordResult])

/-- An empty wire input reaches the original caller in six fetched ARM64
instructions under every schedule preserving its borrowed buffers. -/
theorem decode_empty_scheduled {encoded items : Region} {offset : Nat} {bytes : ByteArray}
    {p : Placement} {authority : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items offset bytes) p authority s)
    (empty : bytes.size = 0) {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (preserves : Crypto.Baseline.Preserves (p.footprint (.decode encoded items offset bytes)) external) :
    ∃ out trace, target.run p authority external (Call.decode encoded items offset bytes).instructionBound s =
      some (out,trace) ∧ trace.length = 6 ∧ target.returned p s out ∧
      (Call.decode encoded items offset bytes).resultAt (machineMemory out) (target.status out) ∧
      ∀ a, p.footprint (.decode encoded items offset bytes) a → out.mem.cells a = s.mem.cells a := by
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
  obtain ⟨serial,trace,path,len,live,endPC,code,mem,sp,saved,vec⟩ :=
    decode_empty_path start native.loaded native.status borrowedCode read protectedInput zero
  rw [native.savedLink] at path endPC
  have budget : trace.length ≤ (Call.decode encoded items offset bytes).instructionBound := by
    simp [len,Call.instructionBound,empty]
  obtain ⟨out,run,cpu,cells⟩ := path.scheduled preserves 0 _ budget s rfl (fun _ _ => rfl)
  have regs := locality_state_of_CPU serial out cpu
  refine ⟨out,trace,run,len,?_,?_,?_⟩
  · change returned p s out
    rw [regs]
    exact ⟨live,endPC,sp,saved,vec⟩
  · change (Call.decode encoded items offset bytes).resultAt (machineMemory out) (out.readReg64 .x0).toNat
    rw [regs]
    simp [Call.resultAt,Rlp.Reference.rlp_decode,empty,code] <;> rfl
  · intro a inside
    rw [← cells a inside,mem]

end Rlp.ARM64
