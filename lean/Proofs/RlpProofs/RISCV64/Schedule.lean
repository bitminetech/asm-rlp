import RlpProofs.RISCV64.ImageProperties
import Proofs.RISCV64.SailBorrowPlacement
import Proofs.RISCV64.SailOpSchedule

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU MemorySchedule Width)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff canExec_cells_eq read8_of_cell)

theorem Op.permissions (op : Op) (s : CPU) (a : Addr) :
    (op.step s).mem.perm a = s.mem.perm a := by
  cases op with
  | core op => exact op.permissions s a
  | shiftRight => rfl

theorem Op.keepsExecutable (op : Op) (s : CPU) (a : Addr)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (executable : (s.mem.perm a).x = true) :
    (op.step s).mem.cells a = s.mem.cells a := by
  cases op with
  | core op => exact op.protected_cell s a allowed (by simp [executable])
  | shiftRight => rfl

/-- Linked code bytes and the complete executable footprint of a Sail fetch. -/
structure LinkedImage (base : Addr) (s : CPU) : Prop where
  loaded : ∀ r : Routine, r.loaded base s
  executable : ∀ r : Routine, s.mem.canExec (r.address base) (byteLength r.instructions + 2) = true

theorem LinkedImage.resume {base : Addr} {s : CPU} {P : Addr → Prop}
    (image : LinkedImage base s) (env : MemorySchedule P) (tick : Nat)
    (protectedCode : ∀ (r : Routine) j, j < byteLength r.instructions + 2 →
      P (r.address base + BitVec.ofNat 64 j)) :
    LinkedImage base (s.write (env.advance tick s)) := by
  have cells (r : Routine) (j : Nat) (inImage : j < byteLength r.instructions + 2) :=
    env.preserves tick s _ (protectedCode r j inImage)
  constructor
  · intro r j hj
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells r j (by omega)).symm)).trans
      (image.loaded r j hj)
  · intro r
    exact (canExec_cells_eq s.mem _ (r.address base) _ (cells r)).symm.trans (image.executable r)

theorem LinkedImage.keep {base : Addr} {s : CPU} (image : LinkedImage base s) (op : Op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    LinkedImage base (op.step s) := by
  constructor
  · intro r j hj
    have px := (allPerm_true_iff s.mem (·.x) (r.address base) _).mp (image.executable r) j (by omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (op.keepsExecutable s _ allowed px))).trans
      (image.loaded r j hj)
  · intro r
    apply (allPerm_true_iff _ (·.x) (r.address base) _).mpr
    intro j inside
    rw [op.permissions]
    exact (allPerm_true_iff _ (·.x) (r.address base) _).mp (image.executable r) j inside

/-- The symbolic path selects from the exact linked instruction table. The
    memory schedule resumes between instructions and the trace records their
    architectural effects. -/
inductive Scheduled (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | stop (tick : Nat) (s : CPU) : Scheduled base env tick s [] s
  | step {tick : Nat} {s out : CPU} {r : Routine} {offset : Nat} {op : Op}
      {events : List (List Access)}
      (position : s.pc = r.address base + BitVec.ofNat 64 offset)
      (aligned : s.pc.toNat % 2 = 0)
      (site : r.opAt offset = some op)
      (allowed : let live := s.write (env.advance tick s)
        (op.accesses live).all (Access.permitted live.mem) = true)
      (tail : Scheduled base env (tick + 1) (op.step (s.write (env.advance tick s))) events out) :
      Scheduled base env tick s (op.accesses (s.write (env.advance tick s)) :: events) out

theorem Scheduled.toSail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : Scheduled base env tick s events out) (image : LinkedImage base s)
    (certified : ∀ r : Routine, r.Certified)
    (protectedCode : ∀ (r : Routine) j, j < byteLength r.instructions + 2 →
      P (r.address base + BitVec.ofNat 64 j))
    (window : ∀ r : Routine, RAMWindow (r.address base) (byteLength r.instructions + 2))
    (operands : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ actual, OpSchedule project Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  induction path generalizing m with
  | stop tick s => exact ⟨m, .nil tick m s, state, fun _ _ => rfl⟩
  | @step tick s out r offset op events position aligned site allowed tail ih =>
    let live := s.write (env.advance tick s)
    let resumed := resumeRAM m live.mem
    have related : StateAgrees resumed live := resumeRAM_registers m s (env.advance tick s) state.regs
    have board' : ScalarBoard resumed := board.replaceRAM _
    have image' := image.resume env tick protectedCode
    have place : ChunkCodePlacement r.instructions (r.address base) live.mem :=
      ⟨window r, image'.executable r, r.packed⟩
    have permit : OperandMemory live (op.accesses live) :=
      ⟨allowed, operands _ List.mem_cons_self⟩
    obtain ⟨ast, next, decoded, projected, step, agree, stable⟩ :=
      r.stepSail (s := live) site position aligned (image'.loaded r) place (certified r) r.valid board' related permit
    obtain ⟨actual, run, final, system⟩ :=
      ih (image'.keep op allowed) (fun e inTail => operands e (List.mem_cons_of_mem _ inTail))
        (board'.of_system stable) agree
    exact ⟨actual, .cons decoded projected step run, final,
      (show SystemRegistersAgree m resumed from fun _ _ => rfl).trans (stable.trans system)⟩

#print axioms Scheduled.toSail

end Rlp.RISCV64
