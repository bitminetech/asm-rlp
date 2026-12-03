import RlpProofs.RISCV64.ControlAuthority

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Rlp.Baseline (Placement)
open Crypto.ARM64.Imported (allPerm_true_iff)

theorem Routine.site_aligned {r : Routine} {off : Nat} {op : Op}
    (site : r.opAt off = some op) : off % 2 = 0 := by
  obtain ⟨loc⟩ := Routine.site site
  have prefixPacked : ∀ bytes ∈ loc.before, ChunkPacked bytes := by
    intro bytes member
    apply r.packed bytes
    rw [loc.partition]
    exact List.mem_append_left _ member
  have regular (chunks : List (Array UInt8))
      (each : ∀ bytes ∈ chunks, ChunkPacked bytes) : byteLength chunks % 2 = 0 := by
    induction chunks with
    | nil => rfl
    | cons bytes tail ih =>
      have size := each bytes List.mem_cons_self
      have parity : bytes.size % 2 = 0 := by unfold ChunkPacked at size; split at size <;> omega
      have later := ih (fun bytes member => each bytes (List.mem_cons_of_mem _ member))
      change (bytes.toList ++ tail.flatMap Array.toList).length % 2 = 0
      rw [List.length_append]
      have bytesLength : bytes.toList.length = bytes.size := rfl
      rw [bytesLength]
      change (bytes.size + byteLength tail) % 2 = 0
      omega
  simpa only [loc.address, Nat.zero_add] using regular loc.before prefixPacked

private theorem bitvec_add_even (a b : Addr) (evenA : a.toNat % 2 = 0) (evenB : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]
  omega

theorem ControlPath.code_permissions {r : Routine} {p : Placement} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base s rows out)
    (entry : LinkedImage p.code.base s)
    (baseAligned : p.code.base.toNat % 4 = 0)
    (codeHeld : ∀ j < byteLength r.instructions + 2,
      p.code.Contains (r.address p.code.base + BitVec.ofNat 64 j)) :
    ∀ row ∈ rows, row.1.pc.toNat % 2 = 0 ∧
      (Access.fetch row.1.pc row.2.width).permitted row.1.mem = true ∧
      (∀ j < 4, p.code.Contains (row.1.pc + BitVec.ofNat 64 j)) := by
  have permissions (m n : Crypto.RISCV64.Memory) (same : ∀ a, m.perm a = n.perm a)
      (h : m.canExec (r.address p.code.base) (byteLength r.instructions + 2) = true) :
      n.canExec (r.address p.code.base) (byteLength r.instructions + 2) = true := by
    apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j inside
    rw [← same]
    exact (allPerm_true_iff _ (·.x) _ _).mp h j inside
  have bound : (r.address p.code.base).toNat % 2 = 0 := by
    apply bitvec_add_even _ _
    · omega
    · cases r <;> decide
  generalize h : entry.executable r = executable
  clear h entry
  induction path with
  | nil => simp
  | @cons before out rows off op pc parsed next ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · have even : before.pc.toNat % 2 = 0 := by
        rw [pc]
        apply bitvec_add_even _ _ bound
        rw [BitVec.toNat_ofNat]
        have aligned := Routine.site_aligned parsed
        omega
      obtain ⟨loc⟩ := Routine.site parsed
      have member : loc.bytes ∈ r.instructions :=
        (congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self)
      have packed := r.packed _ member
      have bytesBounds : 2 ≤ loc.bytes.size ∧ loc.bytes.size ≤ 4 := by
        unfold ChunkPacked at packed
        split at packed <;> omega
      have space : byteLength r.instructions = off + loc.bytes.size + byteLength loc.after := by
        have h := congrArg byteLength loc.partition
        have pos : off = byteLength loc.before := by simpa using loc.address
        simpa [byteLength, pos, Nat.add_assoc] using h
      have fit : off + 4 ≤ byteLength r.instructions + 2 := by omega
      refine ⟨even, ?_, ?_⟩
      · change (before.pc.toNat % 2 == 0 && before.mem.canExec before.pc op.width) = true
        rw [even, beq_self_eq_true, Bool.true_and]
        apply (allPerm_true_iff _ (·.x) _ _).mpr
        intro j inside
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (allPerm_true_iff _ (·.x) _ _).mp executable (off + j) (by rw [← loc.size] at inside; omega)
      · intro j inside
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact codeHeld (off + j) (by omega)
    · exact ih (permissions before.mem (op.step before).mem (fun a => (op.permissions before a).symm)
        executable) row later

#print axioms ControlPath.code_permissions

end Rlp.RISCV64
