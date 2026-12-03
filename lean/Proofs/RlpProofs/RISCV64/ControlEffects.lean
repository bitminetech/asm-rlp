import RlpProofs.RISCV64.ControlCode

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Rlp.Baseline (Event Placement)

theorem ControlPath.sites {r : Routine} {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r base s rows out) :
    ∀ row ∈ rows, ∃ off, row.1.pc = r.address base + BitVec.ofNat 64 off ∧ r.opAt off = some row.2 := by
  induction path with
  | nil => simp
  | @cons before out rows off op pc table tail ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨off, pc, table⟩
    · exact ih row later

theorem ControlPath.executableCells {r : Routine} {base : Addr} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r base s rows out)
    (allowed : ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true) :
    ∀ row ∈ rows, ∀ addr, (s.mem.perm addr).x = true → row.1.mem.cells addr = s.mem.cells addr := by
  induction path with
  | nil => simp
  | @cons before out rows off op pc parsed tail ih =>
    intro row member a exec
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    · have h := ih (fun row seen => allowed row (List.mem_cons_of_mem _ seen)) row later a
      have stay := op.keepsExecutable before a (allowed _ List.mem_cons_self) exec
      rw [op.permissions] at h
      exact (h exec).trans stay

theorem ControlPath.measure_effects {p : Placement} {state : State} {out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath .measure p.code.base state.cpu rows out)
    (entry : state.cpu.pc = Routine.measure.address p.code.base) :
    supportedEffects .measure state (rows.map fun row => observation row.2 row.1) := by
  dsimp only [supportedEffects]
  intro event member
  obtain ⟨row, inPath, rfl⟩ := List.mem_map.mp member
  obtain ⟨off, pc, site⟩ := path.sites row inPath
  have start : state.cpu.pc - BitVec.ofNat 64 (routine .measure).offset = p.code.base := by
    rw [entry]
    exact BitVec.add_sub_cancel _ _
  refine ⟨.measure, off, row.2, Or.inl rfl, ?_, site⟩
  rw [start]
  exact pc

theorem ControlPath.timing {r : Routine} {p : Placement} {state : State} {out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base state.cpu rows out)
    (image : LinkedImage p.code.base state.cpu) (profile : DecodeProfile state.machine)
    (allowed : ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true) :
    scalarTiming state (rows.map fun row => observation row.2 row.1) := by
  intro event member
  obtain ⟨row, seen, rfl⟩ := List.mem_map.mp member
  obtain ⟨off, pc, parsed⟩ := path.sites row seen
  obtain ⟨loc⟩ := Routine.site parsed
  let original := {state.cpu with pc := row.1.pc}
  have packed : ChunkPacked loc.bytes := r.packed _
    ((congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self))
  have code : r.loaded p.code.base original := image.loaded r
  have live := DecodedBytes.live_chunk loc code
  have certificate := r.certified state.machine loc.before.length profile live.1
  obtain ⟨ast, decoded, projected⟩ :=
    certified_packed_chunk_fetched (s := original) loc code pc packed certificate
  have validOp := r.valid _ ((congrArg (loc.bytes ∈ ·) loc.partition).mpr
    (List.mem_append_right _ List.mem_cons_self))
  rw [loc.decoded] at validOp
  have ordinary : row.2.valid = true := validOp
  have total : byteLength r.instructions = off + loc.bytes.size + byteLength loc.after := by
    have same := congrArg byteLength loc.partition
    have pos : off = byteLength loc.before := by simpa using loc.address
    simpa [byteLength, pos, Nat.add_assoc] using same
  have executable (j : Nat) (inside : j < 2) : (state.cpu.mem.perm (row.1.pc + BitVec.ofNat 64 j)).x = true := by
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ (·.x) _ _).mp (image.executable r) (off + j) (by omega)
  have byte (j : Nat) (inside : j < 2) :
      row.1.mem.read8 (row.1.pc + BitVec.ofNat 64 j) =
        state.cpu.mem.read8 (row.1.pc + BitVec.ofNat 64 j) :=
    read8_of_cell _ (path.executableCells allowed row seen _ (executable j inside))
  have low : row.1.mem.read8 row.1.pc = state.cpu.mem.read8 row.1.pc := by simpa using byte 0 (by decide)
  have high := byte 1 (by decide)
  have sameBits : row.1.mem.read16 row.1.pc = state.cpu.mem.read16 row.1.pc := by
    simp [Arm64.Memory.read16, low, high]
  refine ⟨row.2.width, ast, row.2, decoded, projected, ordinary, rfl, ?_⟩
  simp [observation, fetchFootprint, sameBits]

#print axioms ControlPath.measure_effects
#print axioms ControlPath.timing

end Rlp.RISCV64
