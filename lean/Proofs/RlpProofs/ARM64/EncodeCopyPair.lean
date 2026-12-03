import RlpProofs.ARM64.MeasurePath
import Proofs.ARM64.ImportedFetchMemory

namespace Rlp.ARM64

open Crypto.ARM64.Imported

/-- The actual output loop copies full words and then individual tail bytes. -/
inductive EncodeCopyWidth where
  | word | byte
  deriving DecidableEq

def EncodeCopyWidth.offset : EncodeCopyWidth → Nat
  | .word => 0x47c
  | .byte => 0x490

def EncodeCopyWidth.width : EncodeCopyWidth → Arm64.Width
  | .word => .W64
  | .byte => .W32

def EncodeCopyWidth.size : EncodeCopyWidth → Arm64.MemWidth
  | .word => .X64
  | .byte => .B8

def EncodeCopyWidth.stride (kind : EncodeCopyWidth) : Addr := BitVec.ofNat 64 kind.size.bytes

def EncodeCopyWidth.load (kind : EncodeCopyWidth) : Arm64.Instr :=
  .ldr kind.width kind.size false .x5 (.PostIndex .x3 kind.stride)

def EncodeCopyWidth.store (kind : EncodeCopyWidth) : Arm64.Instr :=
  .str kind.size .x5 (.PostIndex .x11 kind.stride)

def EncodeCopyWidth.loaded (kind : EncodeCopyWidth) (s : Arm64.State) : Arm64.State :=
  ((s.writeReg64 .x3 (s.readReg64 .x3 + kind.stride)).writeReg kind.width .x5
    (s.mem.readSized kind.size false (s.readReg64 .x3))).advancePC

def EncodeCopyWidth.stored (kind : EncodeCopyWidth) (s : Arm64.State) : Arm64.State :=
  let mem := s.mem.writeSized kind.size (s.readReg64 .x11) (s.readReg64 .x5)
  ((s.setMem mem).writeReg64 .x11 (s.readReg64 .x11 + kind.stride)).advancePC

set_option maxRecDepth 4096 in
private theorem EncodeCopyWidth.fetched (kind : EncodeCopyWidth) :
    imageInstruction kind.offset = some kind.load ∧ imageInstruction (kind.offset + 4) = some kind.store := by
  cases kind <;> decide +kernel

private theorem EncodeCopyWidth.eval_load (kind : EncodeCopyWidth) (base : Addr) (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x3) kind.size.bytes = true) :
    (program base).evalInst kind.load s = kind.loaded s := by
  change (if !s.mem.canRead (s.readReg64 .x3) kind.size.bytes
    then s.setStatus (.Exception "permission fault") else kind.loaded s) = _
  rw [readable]
  rfl

private theorem EncodeCopyWidth.eval_store (kind : EncodeCopyWidth) (base : Addr) (s : Arm64.State)
    (writable : s.mem.canWrite (s.readReg64 .x11) kind.size.bytes = true) :
    (program base).evalInst kind.store s = kind.stored s := by
  change (if !s.mem.canWrite (s.readReg64 .x11) kind.size.bytes
    then s.setStatus (.Exception "permission fault") else kind.stored s) = _
  rw [writable]
  rfl

/-- The two actual post-index transfer instructions read exactly the next
source block and retire its one corresponding output store. -/
theorem EncodeCopyWidth.retire_pair (kind : EncodeCopyWidth)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 kind.offset)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base)
    (source : s.mem.canRead (s.readReg64 .x3) kind.size.bytes = true)
    (destination : s.mem.canWrite (s.readReg64 .x11) kind.size.bytes = true)
    (sourceGrant : ∀ lane, lane < kind.size.bytes → P (s.readReg64 .x3 + BitVec.ofNat 64 lane))
    (destGrant : ∀ lane, lane < kind.size.bytes → P (s.readReg64 .x11 + BitVec.ofNat 64 lane)) :
    let after := kind.stored (kind.loaded s)
    ∃ trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 2 ∧
      after.pc = base + BitVec.ofNat 64 (kind.offset + 8) ∧
      (program base).CodeLoaded after.mem ∧
      trace = [measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x3) kind.size.bytes),
        { measureEvent (s.pc + 4#64) s.sp with
          writes := measureByteRange (s.readReg64 .x11) kind.size.bytes }] := by
  let loaded := kind.loaded s
  let after := kind.stored loaded
  have stepLoad : Arm64.Step (program base) s loaded := by
    have step := step_loaded (by cases kind <;> decide) kind.fetched.1 pc mapped live
    rw [kind.eval_load base s source] at step
    exact step
  have next : loaded.pc = base + BitVec.ofNat 64 (kind.offset + 4) := by
    unfold loaded EncodeCopyWidth.loaded
    simp only [Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, pc, BitVec.ofNat_add,
      BitVec.add_assoc]
  have sameOut : loaded.readReg64 .x11 = s.readReg64 .x11 := by
    cases kind <;> simp (config := {decide := true}) [loaded, EncodeCopyWidth.loaded,
      EncodeCopyWidth.width, Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x11]
  have writable : loaded.mem.canWrite (loaded.readReg64 .x11) kind.size.bytes = true := by
    rw [sameOut]
    exact destination
  have stepStore : Arm64.Step (program base) loaded after := by
    have step := step_loaded (state := loaded) (by cases kind <;> decide) kind.fetched.2 next
      (by exact mapped) (by exact live)
    rw [kind.eval_store base loaded writable] at step
    exact step
  have one := ProtectedRetirement.of_step (by cases kind <;> decide) kind.fetched.1 pc mapped live
    (by exact live) stepLoad (by cases kind <;> rfl)
    (fetch_protected code (by rw [imageBytes_eq]; cases kind <;> decide) pc) (by
      simpa [ProtectedAccesses, EncodeCopyWidth.load, dataAccesses, Arm64.evalAddrMode] using sourceGrant)
  have two := ProtectedRetirement.of_step (by cases kind <;> decide) kind.fetched.2 next
    (by exact mapped) (by exact live) (by exact live) stepStore (by cases kind <;> rfl)
    (fetch_protected code (by rw [imageBytes_eq]; cases kind <;> decide) next) (by
      simpa [ProtectedAccesses, EncodeCopyWidth.store, dataAccesses, Arm64.evalAddrMode, sameOut] using destGrant)
  refine ⟨_, .next one (by cases kind <;> rfl) (.next two (by cases kind <;> rfl) (.empty _)),
    rfl, ?_, ?_, ?_⟩
  · change (kind.stored loaded).pc = _
    unfold EncodeCopyWidth.stored
    simp only [Arm64.State.setMem, Arm64.State.writeReg64, Arm64.State.advancePC, next,
      BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  · exact codeLoaded_writeSized (prog := program base) (by exact mapped) kind.size
      (loaded.readReg64 .x11) (loaded.readReg64 .x5) writable
  · have firstEvent : observation kind.load s =
        measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x3) kind.size.bytes) := by
      cases kind <;> rfl
    have secondEvent (t : Arm64.State) : observation kind.store t =
        { measureEvent t.pc t.sp with writes := measureByteRange (t.readReg64 .x11) kind.size.bytes } := by
      cases kind <;> rfl
    have loadPC : loaded.pc = s.pc + 4#64 := by cases kind <;> rfl
    have loadSP : loaded.sp = s.sp := by cases kind <;> rfl
    rw [firstEvent, secondEvent, loadPC, loadSP, sameOut]

end Rlp.ARM64
