import RlpProofs.RISCV64.MeasureControl
import RlpProofs.RISCV64.MeasureLeafControl

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr)

theorem ChildScan.exit_pc {base : Addr} {s out : CPU} {count : Nat} {over : Bool}
    (path : ChildScan base s count over out) :
    out.pc = Routine.measure.address base + (if over then 0xca#64 else 0x9a#64) := by
  induction path with
  | done s pc equal =>
    rw [(measure_child_done s equal).1, pc, BitVec.add_assoc]
    rfl
  | overflow s pc target => exact target
  | step pc back tail ih => exact ih

theorem measure_list_control {base : Addr} (s out : CPU) (count : Nat) (over : Bool)
    (pc : s.pc = Routine.measure.address base + 0x6c#64)
    (scan : ChildScan base (runMeasureListSetup s) count over out) :
    ∃ rows, ControlPath .measure base s rows (if over then out else finishMeasureList out) ∧
      rows.length ≤ 36 + count := by
  obtain ⟨childRows, childPath, childCount⟩ := scan.control
  have prefixPath := (measure_list_setup_control s pc).append childPath
  cases over with
  | true =>
    exact ⟨_, prefixPath, by
      rw [List.length_append, childCount]
      change 4 + count ≤ 36 + count
      omega⟩
  | false =>
    have headerPC : out.pc = Routine.measure.address base + BitVec.ofNat 64 HeaderLoop.list.prepareOffset :=
      scan.exit_pc
    obtain ⟨headerRows, headers, headerCount⟩ := HeaderLoop.list.finish_control out headerPC
    refine ⟨_, prefixPath.append headers, ?_⟩
    rw [List.length_append, List.length_append, childCount]
    change 4 + count + headerRows.length ≤ 36 + count
    omega

#print axioms measure_list_control

end Rlp.RISCV64
