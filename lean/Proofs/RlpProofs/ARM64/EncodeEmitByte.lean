import RlpProofs.ARM64.MeasurePath
import Proofs.ARM64.ImportedFetchMemory

namespace Rlp.ARM64
open Crypto.ARM64.Imported

def encodeByteEvent (pc sp addr : Addr) : Rlp.Baseline.Event :=
  { measureEvent pc sp with writes := [addr] }

/-- Each encoder prefix or length digit store writes the architectural low
byte exactly once and advances the actual X11 output cursor. -/
theorem encode_emit_byte {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (src : BitVec 5) (inside : off + 4 ≤ imageBytes)
    (decoded : imageInstruction off = some (.str .B8 (.gpr src) (.PostIndex .x11 1#64)))
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (writable : s.mem.canWrite (s.readReg64 .x11) 1 = true)
    (grant : P (s.readReg64 .x11)) :
    let dst := s.readReg64 .x11
    let value := (s.readReg64 (.gpr src)).truncate 8
    let mem := s.mem.write8 dst value
    let after := ((s.setMem mem).writeReg64 .x11 (dst + 1#64)).advancePC
    ProtectedPrefix P base ret s [encodeByteEvent s.pc s.sp dst] after ∧
      (program base).CodeLoaded after.mem ∧ after.mem.read8 dst = value := by
  let dst := s.readReg64 .x11
  let reg := s.readReg64 (.gpr src)
  let value := reg.truncate 8
  let mem := s.mem.write8 dst value
  let after := ((s.setMem mem).writeReg64 .x11 (dst + 1#64)).advancePC
  have bound : off < 2^64 := by rw [imageBytes_eq] at inside; omega
  have physical : Arm64.Step (program base) s after := by
    have step := step_loaded bound decoded pc loaded running
    change Arm64.Step (program base) s
      (if !s.mem.canWrite dst 1 then s.setStatus (.Exception "permission fault") else after) at step
    rw [show s.mem.canWrite dst 1 = true from writable] at step
    exact step
  let inst := Arm64.Instr.str .B8 (.gpr src) (.PostIndex .x11 1#64)
  have access : ProtectedAccesses P inst s := by
    intro access member lane fits
    simp [inst, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes] at member
    subst access
    have zero : lane = 0 := by have : lane < 1 := fits; omega
    subst lane
    simpa [BitVec.add_zero] using grant
  have one := ProtectedRetirement.of_step bound decoded pc loaded running (by exact running)
    physical rfl (fetch_protected code inside pc) access
  have event : observation inst s = encodeByteEvent s.pc s.sp dst := by
    simp [inst, encodeByteEvent, observation, measureEvent, measureByteRange,
      dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, timingInputs, dst]
    refine ⟨rfl, ?_⟩
    change [s.readReg64 .x11 + 0#64] = [s.readReg64 .x11]
    rw [BitVec.add_zero]
  have path : ProtectedPrefix P base ret s [observation inst s] after := .next one rfl (.empty _)
  refine ⟨event ▸ path, ?_, ?_⟩
  · exact codeLoaded_writeSized (prog := program base) loaded .B8 dst reg writable
  · simp [after, Arm64.State.setMem, mem, value]

end Rlp.ARM64
