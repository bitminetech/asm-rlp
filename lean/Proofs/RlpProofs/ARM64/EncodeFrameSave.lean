import RlpProofs.ARM64.EncodeFramePush

namespace Rlp.ARM64
open Crypto.ARM64.Imported

theorem EncodeFrameSave.event (site : EncodeFrameSave) (s : Arm64.State) :
    observation site.instr s = encodeSizeSavePair s.pc s.sp (s.sp+site.shift) := by
  cases site <;>
    simp [observation, EncodeFrameSave.instr, EncodeFrameSave.shift, EncodeFrameSave.first,
      EncodeFrameSave.second, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      encodeSizeSavePair, measureEvent, timingInputs] <;> repeat' first | apply And.intro | rfl

/-- The two offset stack stores in the native encoder's prologue. -/
inductive EncodeFrameSave where | args | scratchOutput

def EncodeFrameSave.site : EncodeFrameSave → Nat
  | .args => 0x398
  | .scratchOutput => 0x39c

def EncodeFrameSave.shift : EncodeFrameSave → Addr
  | .args => 16#64
  | .scratchOutput => 32#64

def EncodeFrameSave.first : EncodeFrameSave → Arm64.Reg
  | .args => .x19
  | .scratchOutput => .x21

def EncodeFrameSave.second : EncodeFrameSave → Arm64.Reg
  | .args => .x20
  | .scratchOutput => .x22

def EncodeFrameSave.instr (save : EncodeFrameSave) : Arm64.Instr :=
  .stp .W64 save.first save.second (.Offset .sp save.shift)

def EncodeFrameSave.memory (save : EncodeFrameSave) (s : Arm64.State) : Arm64.Memory :=
  writePair s.mem (s.sp + save.shift) (s.readReg64 save.first) (s.readReg64 save.second)

set_option maxRecDepth 8192 in
/-- Each save writes its real pair of callee-saved registers into its own
granted frame slots while retaining the linked image. -/
theorem EncodeFrameSave.retire (save : EncodeFrameSave)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 save.site)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base)
    (aligned : s.spAligned = true)
    (write0 : s.mem.canWrite (s.sp + save.shift) 8 = true)
    (write8 : s.mem.canWrite (s.sp + save.shift + 8#64) 8 = true)
    (owns : ∀ i, i < 16 → P (s.sp + save.shift + BitVec.ofNat 64 i)) :
    ProtectedPrefix P base ret s [observation save.instr s] (s.setMem (save.memory s)).advancePC ∧
      (program base).CodeLoaded (save.memory s) := by
  have decoded : imageInstruction save.site = some save.instr := by cases save <;> decide +kernel
  have small : save.site < 2^64 := by cases save <;> decide
  have actual := step_loaded small decoded pc mapped live
  let addr := s.sp + save.shift
  let after := (s.setMem (save.memory s)).advancePC
  change Arm64.Step (program base) s (if !s.spAligned
    then s.setStatus (.Exception "SP alignment fault")
    else if !(s.mem.canWrite addr 8 && s.mem.canWrite (addr + 8#64) 8)
      then s.setStatus (.Exception "permission fault") else after) at actual
  rw [show s.spAligned = true from aligned, show s.mem.canWrite addr 8 = true from write0,
    show s.mem.canWrite (addr + 8#64) 8 = true from write8] at actual
  have step : Arm64.Step (program base) s after := actual
  have access : ProtectedAccesses P save.instr s := by
    intro access member lane fits
    simp [EncodeFrameSave.instr, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.State.readReg64] at member
    rcases member with rfl | rfl
    · exact owns lane (by have : lane < 8 := fits; omega)
    · have width : lane < 8 := fits
      have covered := owns (8 + lane) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at covered
      exact covered
  have retirement := ProtectedRetirement.of_step small decoded pc mapped live (by exact live) step
    rfl (fetch_protected code (by rw [imageBytes_eq]; cases save <;> decide) pc) access
  have keep0 := codeLoaded_writeSized (prog := program base) mapped .X64 addr (s.readReg64 save.first) write0
  have keep8 := codeLoaded_writeSized (prog := program base) keep0 .X64 (addr + 8#64)
    (s.readReg64 save.second) (by simpa only [canWrite_writeSized] using write8)
  exact ⟨.next retirement rfl (.empty _), keep8⟩

end Rlp.ARM64
