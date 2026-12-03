import RlpProofs.RISCV64.EncodeFetchOnly
import RlpProofs.RISCV64.EncodeRegisterFrame

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Rlp.Baseline (Placement)
open Rlp.Layout (Call)

theorem position_row_sites {sites : List (Nat × Op)} {s : CPU} {row : CPU × Op}
    (seen : row ∈ positionRows s sites) : row.2 ∈ sites.map Prod.snd := by
  induction sites generalizing s with
  | nil => cases seen
  | cons head tail ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih later)

theorem encoder_rows_supported_scope {c : Call} {p : Placement} {rows : List (CPU × Op)}
    {sites : List (Nat × Op)} (members : ∀ row ∈ rows, row.2 ∈ sites.map Prod.snd)
    (fetch : sites.all (fun row => encoderFetchOnly row.2) = true) :
    AuthorizedRows c p rows := by
  intro row seen a requested
  obtain ⟨site,inside,eq⟩ := List.mem_map.mp (members row seen)
  have ordinary : encoderFetchOnly row.2 = true := eq ▸ List.all_eq_true.mp fetch site inside
  rw [encoder_fetch_only_access row.2 row.1 ordinary] at requested
  obtain rfl := List.mem_singleton.mp requested
  exact True.intro

theorem encoder_rows_supported_registers {routine : Routine} {base : Addr}
    {s out : CPU} {rows : List (CPU × Op)} {sites : List (Nat × Op)} {changed : List Reg}
    (execution : ControlPath routine base s rows out)
    (members : ∀ row ∈ rows, row.2 ∈ sites.map Prod.snd)
    (writes : sites.all (fun row => (encodeWrites row.2).all fun r => decide (r ∈ changed)) = true)
    (reg : Reg) (unchanged : reg ∉ changed) :
    out.reg reg = s.reg reg := by
  apply execution.encode_register_frame
  intro row seen altered
  obtain ⟨site,inside,eq⟩ := List.mem_map.mp (members row seen)
  exact unchanged (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp writes site inside) reg (eq.symm ▸ altered)))

#print axioms encoder_rows_supported_scope
#print axioms encoder_rows_supported_registers

end Rlp.RISCV64
