import RlpProofs.RISCV64.ControlPath

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Authority Region)
open Crypto.Keccak256 (byteLength)
open Rlp.Baseline (Placement Event)

theorem Routine.offset_bound {r : Routine} {off : Nat} {op : Op}
    (site : r.opAt off = some op) : off < byteLength r.instructions + 2 := by
  obtain ⟨bytes⟩ := Routine.site site
  have pos := bytes.address
  rw [bytes.partition]
  simp only [byteLength, List.flatMap_append, List.length_append] at pos ⊢
  omega

private theorem control_first_pc {r : Routine} {p : Placement} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base s rows out)
    (code : ∀ (r : Routine) j, j < byteLength r.instructions + 2 →
      p.code.Contains (r.address p.code.base + BitVec.ofNat 64 j))
    (endsInCode : p.code.Contains out.pc) : p.code.Contains s.pc := by
  cases path with
  | nil => exact endsInCode
  | @cons _ _ _ off _ pc table _ =>
    rw [pc]
    exact code r off (Routine.offset_bound table)

theorem ControlPath.noCallerReturn {r : Routine} {p : Placement} {s out : CPU} {rows : List (CPU × Op)}
    (path : ControlPath r p.code.base s rows out)
    (code : ∀ (r : Routine) j, j < byteLength r.instructions + 2 →
      p.code.Contains (r.address p.code.base + BitVec.ofNat 64 j))
    (endsInCode : p.code.Contains out.pc) (callerOutside : ¬p.code.Contains p.returnAddress) :
    ∀ row ∈ rows, atCallerReturn p row.2 (row.2.step row.1) = false := by
  induction path with
  | nil => simp
  | @cons before out rows off op pc table trail ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · have alive := control_first_pc trail code endsInCode
      have ordinary : (op.step before).pc ≠ p.returnAddress := by
        intro bad
        exact callerOutside (bad ▸ alive)
      simp [atCallerReturn, ordinary]
    · exact ih endsInCode row later

end Rlp.RISCV64
