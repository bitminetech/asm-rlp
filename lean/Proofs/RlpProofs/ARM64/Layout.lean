import RlpProofs.ARM64.Native
import RlpProofs.Word

namespace Rlp.ARM64

open Rlp.Layout

theorem resume_cell_eq {before : Arm64.State} {external : Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    {addr : Addr} (preserved : external (machineMemory before) addr = machineMemory before addr) :
    (resume external before).mem.cells addr = before.mem.cells addr := by
  cases cell : before.mem.cells addr with
  | none => simp [resume, cell]
  | some mapped =>
    obtain ⟨perms, byte⟩ := mapped
    simp only [resume, cell, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [preserved]
    simp [machineMemory, Arm64.Memory.read8, cell]

theorem resume_identity (before : Arm64.State) : resume id before = before := by
  have cells : (resume id before).mem.cells = before.mem.cells := by
    funext addr
    exact resume_cell_eq (before := before) (external := id) rfl
  have memory : (resume id before).mem = before.mem := by
    cases hleft : (resume id before).mem
    cases hright : before.mem
    rw [hleft, hright] at cells
    exact congrArg Arm64.Memory.mk cells
  cases before
  simp only [resume] at memory ⊢
  rw [memory]

theorem read_word_at {state : Arm64.State} {base : Addr} {offset value : Nat}
    (word : WordAt (machineMemory state) base offset value) :
    state.mem.read64 (base + BitVec.ofNat 64 offset) = BitVec.ofNat 64 value :=
  Rlp.Layout.read_word_at word

theorem write_word_at (state : Arm64.State) (base : Addr) (offset value : Nat)
    (bound : value < 2 ^ 64) :
    WordAt (state.mem.write64 (base + BitVec.ofNat 64 offset) (BitVec.ofNat 64 value)).read8
      base offset value :=
  Rlp.Layout.write_word_at state.mem base offset value bound

end Rlp.ARM64
