import RlpProofs.ARM64.MeasurePath

set_option maxRecDepth 16384

namespace Rlp.ARM64
open Crypto.ARM64.Imported

private def loadOffset : Arm64.Instr := .ldr .W64 .X64 false .x2 (.Offset .x0 8)
private def addOffset : Arm64.Instr := .addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0
private def loadCount : Arm64.Instr := .ldr .W64 .X64 false .x3 (.Offset .x0 16)
private def testEmpty : Arm64.Instr := .cbz .W64 false .x3 0x1f8

set_option maxRecDepth 16384 in
private theorem start_sites : imageInstruction 0 = some loadOffset ∧ imageInstruction 4 = some addOffset ∧
    imageInstruction 8 = some loadCount ∧ imageInstruction 12 = some testEmpty := by decide +kernel

structure DecodeStart (s t : Arm64.State) : Prop where
  encoded : t.readReg64 .x2 = s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8)
  size : t.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0 + 16)
  items : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .x30 = s.readReg64 .x30
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  registers : nonvolatile t = nonvolatile s
  vectors : t.vregs = s.vregs

theorem decode_start {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (read : ∀ off ∈ [8,16], s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true)
    (header : ∀ off ∈ [8,16], ∀ i, i < 8 → P ((s.readReg64 .x0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 i)) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 4 ∧ trace = startEvents base s.sp (s.readReg64 .x0) ∧
      t.pc = (if s.mem.read64 (s.readReg64 .x0+16) = 0 then base+0x204 else base+0x10) ∧
      DecodeStart s t := by
  let a := readWordResult s 2 0 8
  let b := addWordResult a 2 0 2
  let c := readWordResult b 3 0 16
  let destination : Addr := if s.mem.read64 (s.readReg64 .x0 + 16) = 0 then base+0x204 else base+0x10
  let d := c.setPC destination
  have pc0 : s.pc = base + BitVec.ofNat 64 0 := by simp [pc]
  have pa : a.pc = base + BitVec.ofNat 64 4 := by simp [a,readWordResult,pc]
  have pb : b.pc = base + BitVec.ofNat 64 8 := by simp [b,a,addWordResult,readWordResult,pc,BitVec.add_assoc]
  have pc12 : c.pc = base + BitVec.ofNat 64 12 := by simp [c,b,a,addWordResult,readWordResult,pc,BitVec.add_assoc]
  have arg : b.readReg64 .x0 = s.readReg64 .x0 := by simp (config := {decide := true})
    [a,b,readWordResult,addWordResult,Arm64.Reg.x0]
  have ca : c.readReg64 .x3 = s.mem.read64 (s.readReg64 .x0+16) := by
    simp (config := {decide := true}) [c,readWordResult,Arm64.Reg.x3]
    change b.mem.read64 (b.readReg64 .x0 + 16) = _
    rw [arg]
    rfl
  have stepA : Arm64.Step (program base) s a :=
    readWord_step (by decide) start_sites.1 pc0 mapped running (read 8 (by simp))
  have stepB : Arm64.Step (program base) a b :=
    addWord_step (by decide) start_sites.2.1 pa mapped running
  have stepC : Arm64.Step (program base) b c :=
    readWord_step (by decide) start_sites.2.2.1 pb mapped running
      (show b.mem.canRead (b.readReg64 .x0 + 16) 8 = true by rw [arg]; exact read 16 (by simp))
  have cd := step_loaded (state := c) (base := base) (offset := 12) (by decide) start_sites.2.2.2 pc12 mapped running
  have stepD : Arm64.Step (program base) c d := by
    by_cases empty : s.mem.read64 (s.readReg64 .x0 + 16#64) = 0#64 <;>
      simpa [d,destination,empty, testEmpty,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.State.readReg, ca,pc12,Arm64.State.advancePC,Arm64.State.setPC,
      BitVec.add_assoc] using cd
  have ra := ProtectedRetirement.of_step (s := s) (t := a) (by decide) start_sites.1 pc0 mapped running running stepA (by rfl)
    (fetch_protected code (by decide) pc0) (by
      intro access mem i hi
      simp [loadOffset,dataAccesses] at mem
      subst access
      exact header 8 (by simp) i hi)
  have rb := ProtectedRetirement.of_step (s := a) (t := b) (by decide) start_sites.2.1 pa mapped running running stepB (by rfl)
    (fetch_protected code (by decide) pa) (by simp [addOffset,ProtectedAccesses,dataAccesses])
  have rc := ProtectedRetirement.of_step (s := b) (t := c) (by decide) start_sites.2.2.1 pb mapped running running stepC (by rfl)
    (fetch_protected code (by decide) pb) (by
      intro access mem i hi
      simp [loadCount,dataAccesses] at mem
      subst access
      simpa [Arm64.evalAddrMode,arg] using header 16 (by simp) i hi)
  have rd := ProtectedRetirement.of_step (s := c) (t := d) (by decide) start_sites.2.2.2 pc12 mapped running running stepD (by rfl)
    (fetch_protected code (by decide) pc12) (by simp [testEmpty,ProtectedAccesses,dataAccesses])
  have path : ProtectedPrefix P base ret s _ d :=
    .next ra rfl (.next rb rfl (.next rc rfl (.next rd rfl (.empty _))))
  refine ⟨d,_,path,rfl,?_,rfl,?_,ca,?_,?_,rfl,rfl,rfl,?_,rfl⟩
  · change [measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x0+8) 8),measureEvent a.pc s.sp,
      measureEvent b.pc s.sp (measureByteRange (b.readReg64 .x0+16) 8),measureEvent c.pc s.sp] = _
    simp only [startEvents,pc,pa,pb,pc12,arg]; rfl
  all_goals simp (config := {decide := true}) [d,c,b,a,readWordResult,addWordResult,
    Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x30]

end Rlp.ARM64
