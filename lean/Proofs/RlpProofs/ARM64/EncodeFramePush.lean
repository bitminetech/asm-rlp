import RlpProofs.ARM64.EncodeFrameEvents
import RlpProofs.ARM64.DecodePair
import Proofs.ARM64.ImportedFetchMemory
import Proofs.ARM64.ImportedZeroPad

namespace Rlp.ARM64
open Crypto.ARM64.Imported

def encodeStack (s : Arm64.State) : Addr := s.sp + (-48#64)
def encodeInitialFrame (s : Arm64.State) : Arm64.Memory :=
  writePair s.mem (encodeStack s) (s.readReg64 .x29) (s.readReg64 .x30)
private def pushWith (s : Arm64.State) (memory : Arm64.Memory) (stack : Addr) : Arm64.State :=
  ((s.setMem memory).writeReg64 .sp stack).advancePC

def encodeFramePushed (s : Arm64.State) : Arm64.State :=
  pushWith s (encodeInitialFrame s) (encodeStack s)

private theorem pushWith_running {s : Arm64.State} (memory : Arm64.Memory) (stack : Addr)
    (live : s.status = .Running) : (pushWith s memory stack).status = .Running := live

private theorem pushWith_facts (s : Arm64.State) (memory : Arm64.Memory) (stack : Addr) :
    (pushWith s memory stack).sp = stack ∧ (pushWith s memory stack).pc = s.pc + 4#64 ∧
      (pushWith s memory stack).mem = memory ∧ (pushWith s memory stack).status = s.status :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem encodeFramePushed_facts (s : Arm64.State) :
    (encodeFramePushed s).sp = encodeStack s ∧ (encodeFramePushed s).pc = s.pc + 4#64 ∧
      (encodeFramePushed s).mem = encodeInitialFrame s ∧ (encodeFramePushed s).status = s.status :=
  pushWith_facts s (encodeInitialFrame s) (encodeStack s)

theorem encodeFramePushed_registers (s : Arm64.State) :
    (encodeFramePushed s).regs = s.regs ∧ (encodeFramePushed s).vregs = s.vregs := by
  have unchanged (q : Arm64.State) (m : Arm64.Memory) (sp : Addr) :
      (pushWith q m sp).regs = q.regs ∧ (pushWith q m sp).vregs = q.vregs := ⟨rfl, rfl⟩
  exact unchanged _ _ _

theorem encodeFramePushed_writable (s : Arm64.State) (addr : Addr) (n : Nat) :
    (encodeFramePushed s).mem.canWrite addr n = s.mem.canWrite addr n := by
  rw [(encodeFramePushed_facts s).2.2.1]
  simp only [encodeInitialFrame, writePair, canWrite_write64]

private def encodePush : Arm64.Instr := .stp .W64 .x29 .x30 (.PreIndex .sp (-48#64))

set_option maxRecDepth 8192 in
/-- This is encode's 48-byte frame, entered by the fetched pre-index store.
Both saved registers go to the new frame before the stack cursor advances. -/
theorem encode_push_frame {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x390#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (aligned : s.spAligned = true)
    (write0 : s.mem.canWrite (encodeStack s) 8 = true)
    (write8 : s.mem.canWrite (encodeStack s + 8#64) 8 = true)
    (owns : ∀ i, i < 16 → P (encodeStack s + BitVec.ofNat 64 i)) :
    ProtectedPrefix P base ret s [encodeSizeSavePair (base+0x390#64) s.sp (encodeStack s)] (encodeFramePushed s) ∧
      (program base).CodeLoaded (encodeFramePushed s).mem := by
  have decoded : imageInstruction 0x390 = some encodePush := by decide +kernel
  have actual := step_loaded (by decide) decoded pc mapped live
  change Arm64.Step (program base) s (if !s.spAligned
    then s.setStatus (.Exception "SP alignment fault")
    else if !(s.mem.canWrite (encodeStack s) 8 && s.mem.canWrite (encodeStack s + 8#64) 8)
      then s.setStatus (.Exception "permission fault") else encodeFramePushed s) at actual
  rw [aligned, write0, write8] at actual
  have step : Arm64.Step (program base) s (encodeFramePushed s) := actual
  have access : ProtectedAccesses P encodePush s := by
    intro access member lane fits
    simp [encodePush, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.State.readReg64] at member
    rcases member with rfl | rfl
    · exact owns lane (by have : lane < 8 := fits; omega)
    · have bound : lane < 8 := fits
      have covered := owns (8 + lane) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at covered
      exact covered
  have fetch : ∀ lane, lane < 4 → P (s.pc + BitVec.ofNat 64 lane) :=
    fetch_protected (off := 0x390) code (by rw [imageBytes_eq]; decide) pc
  have active : (encodeFramePushed s).status = .Running :=
    pushWith_running (encodeInitialFrame s) (encodeStack s) live
  have retirement := ProtectedRetirement.of_step (s := s) (t := encodeFramePushed s)
    (by decide) decoded pc mapped live active step rfl fetch access
  have keep0 := codeLoaded_writeSized (prog := program base) mapped .X64 (encodeStack s) (s.readReg64 .x29) write0
  have keep8 := codeLoaded_writeSized (prog := program base) keep0 .X64 (encodeStack s + 8#64)
    (s.readReg64 .x30) (by simpa only [canWrite_writeSized] using write8)
  have event : observation encodePush s = encodeSizeSavePair (base+0x390#64) s.sp (encodeStack s) := by
    simp [observation, encodePush, encodeSizeSavePair, measureEvent, dataAccesses,
      Arm64.evalAddrMode, Arm64.MemWidth.bytes, pc, encodeStack, timingInputs]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← event]
    exact .next retirement rfl (.empty _)
  · rw [(encodeFramePushed_facts s).2.2.1]
    change (program base).CodeLoaded
      ((s.mem.writeSized .X64 (encodeStack s) (s.readReg64 .x29)).writeSized .X64
        (encodeStack s + 8#64) (s.readReg64 .x30))
    exact keep8

end Rlp.ARM64
