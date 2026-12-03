import RlpModels.ARM64.Execution
import Proofs.ARM64.ImportedFetchBinding

namespace Rlp.ARM64

/-- Decode the recorded word at an image-relative byte offset. -/
def imageInstruction (offset : Nat) : Option Arm64.Instr :=
  ((program 0).readWordOff offset).bind Arm64.decode

theorem program_no_hooks (base address : Addr) : (program base).externAt? address = none := by
  simp [program, Arm64.Program.ofWords, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    List.findSome?]

theorem fetch_at_offset {base : Addr} {offset : Nat} {instruction : Arm64.Instr}
    (bound : offset < 2 ^ 64) (image : imageInstruction offset = some instruction) :
    (program base).fetch (base + BitVec.ofNat 64 offset) = some instruction := by
  have displacement :
      ((base + BitVec.ofNat 64 offset - base)).toNat = offset := by
    rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  unfold Arm64.Program.fetch
  rw [program_no_hooks]
  change ((program base).readWordOff ((base + BitVec.ofNat 64 offset - base).toNat)).bind
    Arm64.decode = some instruction
  rw [displacement]
  exact image

/-- A closed decoder certificate justifies the real fetch in any loaded state. -/
theorem fetch_loaded {base : Addr} {offset : Nat} {state : Arm64.State} {instruction : Arm64.Instr}
    (bound : offset < 2 ^ 64) (image : imageInstruction offset = some instruction)
    (pc : state.pc = base + BitVec.ofNat 64 offset) (loaded : (program base).CodeLoaded state.mem) :
    (program base).fetchMem state.mem state.pc = some instruction := by
  apply Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded
  rw [pc]
  exact fetch_at_offset bound image

theorem step_loaded {base : Addr} {offset : Nat} {state : Arm64.State} {instruction : Arm64.Instr}
    (bound : offset < 2 ^ 64) (image : imageInstruction offset = some instruction)
    (pc : state.pc = base + BitVec.ofNat 64 offset) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) :
    Arm64.Step (program base) state ((program base).evalInst instruction state) :=
  .exec running (fetch_loaded bound image pc loaded)

end Rlp.ARM64
