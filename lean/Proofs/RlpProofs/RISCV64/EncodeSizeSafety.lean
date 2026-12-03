import RlpProofs.RISCV64.EncodeSizeSerialState
import RlpProofs.RISCV64.NestedSafety

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Baseline (Authority)
open Crypto.Keccak256 (byteLength)
open Rlp.Baseline (Event Placement SafeTrace StackAccess)
open Rlp.Layout

private theorem ControlPath.code_scope {r : Routine} {p : Placement} {s t : CPU} {rows : List (CPU × Op)}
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

theorem EncodeSizeSerial.safe {c : Call} {p : Placement} {authority : Authority}
    {s : State} (path : EncodeSizeSerial p c s.cpu) (entry : Entry c p authority s)
    (place : p.valid c authority)
    (history : ReadsAfterWrites c p [] path.events)
    (stack : ∀ e ∈ path.events, ∀ rest, StackAccess p.stack e rest) :
    SafeTrace c p authority [] path.events := by
  let rows := path.startRows ++ (path.measureRows ++ (path.sizeRows ++
    (path.restoreRows ++ [(path.beforeReturn, measureRet)])))
  have link : ControlPath .encodeSize p.code.base path.beforeReturn
      [(path.beforeReturn,measureRet)] (measureRet.step path.beforeReturn) :=
    .cons path.returnsAt encode_size_return_site (.nil _)
  have eval : rows.map (fun row => observation row.2 row.1) = path.events := by
    simp only [rows, EncodeSizeSerial.events, List.map_append, List.map_cons, List.map_nil]
  rw [← eval] at history stack ⊢
  apply safe_linked_observations place _ _ _ history
  · intro row seen
    have caseOf := seen
    simp only [rows, List.mem_append, List.mem_singleton] at caseOf
    rcases caseOf with h | h | h | h | rfl
    · exact path.startGrant row h
    · exact path.measureGrant row h
    · exact path.sizeGrant row h
    · exact path.restoreGrant row h
    · intro operand member
      have only : operand = .fetch path.beforeReturn.pc 2 := List.mem_singleton.mp member
      rw [only]
      exact True.intro
  · intro row seen j lane
    simp only [rows, List.mem_append, List.mem_singleton] at seen
    rcases seen with h | h | h | h | rfl
    · exact path.startPath.code_scope (entry.code .encodeSize) row h j lane
    · exact path.measurePath.code_scope (entry.code .measure) row h j lane
    · exact path.sizePath.code_scope (entry.code .encodeSize) row h j lane
    · exact path.restorePath.code_scope (entry.code .encodeSize) row h j lane
    · exact link.code_scope (entry.code .encodeSize) _ List.mem_cons_self j lane
  · intro e rest grouped
    apply stack e _ rest
    rcases grouped with direct | ⟨prev, later⟩
    · rw [direct]; exact List.mem_cons_self
    · rw [later]; exact List.mem_append_right _ List.mem_cons_self

#print axioms EncodeSizeSerial.safe

end Rlp.RISCV64
