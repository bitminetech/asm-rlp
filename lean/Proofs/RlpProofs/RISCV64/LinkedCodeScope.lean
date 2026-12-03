import RlpProofs.RISCV64.ControlEffects

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Keccak256 (byteLength)
open Rlp.Baseline (Placement)

theorem ControlPath.code_scope {r : Routine} {p : Placement} {s t : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base s rows t)
    (held : ∀ j, j < byteLength r.instructions + 2 →
      p.code.Contains (r.address p.code.base + BitVec.ofNat 64 j)) :
    ∀ row ∈ rows, ∀ j < 4, p.code.Contains (row.1.pc + BitVec.ofNat 64 j) := by
  intro row member lane below
  obtain ⟨off, pc, parsed⟩ := path.sites row member
  obtain ⟨loc⟩ := Routine.site parsed
  have occurs : loc.bytes ∈ r.instructions := (congrArg (loc.bytes ∈ ·) loc.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have packed := r.packed loc.bytes occurs
  have enough : 2 ≤ loc.bytes.size := by unfold ChunkPacked at packed; split at packed <;> omega
  have bound : off + loc.bytes.size ≤ byteLength r.instructions := by
    have sum := congrArg byteLength loc.partition
    have pos : off = byteLength loc.before := by simpa using loc.address
    have total : byteLength r.instructions = off + loc.bytes.size + byteLength loc.after := by
      simpa [byteLength, pos, Nat.add_assoc] using sum
    omega
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact held (off + lane) (by omega)

end Rlp.RISCV64
