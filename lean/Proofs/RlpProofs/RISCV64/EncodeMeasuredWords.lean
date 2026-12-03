import RlpProofs.RISCV64.EncodeMeasured
import RlpProofs.RISCV64.EncodeSizeWrittenRoot

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

theorem encode_measure_success_shape {records : Array Record} {payload : ByteArray}
    (wf : WellFormed records payload) {scratch : Nat} {expected : Array Nat}
    (success : rlp_measure records payload scratch = .ok expected) :
    scratchSize records.size ≤ scratch ∧
      (∀ i < records.size, subtreeLength records payload i < wordLimit) ∧
      measureCallCutoff records payload scratch = 0 := by
  have room : scratchSize records.size ≤ scratch := by
    by_contra no
    rw [measure_short records payload scratch (by omega)] at success
    cases success
  have rootFits : subtreeLength records payload 0 < wordLimit := by
    by_contra large
    have no := measure_sufficient records payload scratch room
    change rlp_measure records payload scratch = (if subtreeLength records payload 0 ≥ wordLimit then .error .lengthOverflow
      else .ok (lengths records payload)) at no
    rw [if_pos (by omega)] at no
    rw [no] at success
    cases success
  have fits (i : Nat) (inside : i < records.size) : subtreeLength records payload i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root wf i inside) rootFits
  refine ⟨room, fits, ?_⟩
  rw [measureCallCutoff, if_neg (by omega)]
  exact cutoff_zero fits

private theorem measurement_loop_stores_one (items data scratch : Addr)
    {rs : Array Record} {payload : ByteArray} (n : Nat)
    (fits : ∀ j < n, subtreeLength rs payload j < wordLimit) (i : Nat) (inside : i < n) :
    writeSite 0xbc (cellAt scratch i) ∈ measureLoopEvents items data scratch rs payload n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have fit := fits n (by omega)
    simp only [measureLoopEvents, if_pos fit, List.mem_append]
    by_cases top : i = n
    · subst i
      exact Or.inr (Or.inl (by simp [measureStoreEvents]))
    · exact Or.inr (Or.inr (ih (fun j hj => fits j (by omega)) (by omega)))

theorem encode_measure_writes_length (items data scratch : Region) (io bo : Nat)
    {rs : Array Record} {payload : ByteArray} (wf : WellFormed rs payload)
    {expected : Array Nat} (result : rlp_measure rs payload scratch.bytes = .ok expected)
    (i : Nat) (inside : i < rs.size) :
    writeSite 0xbc (cellAt scratch.base i) ∈ measureCallEvents items data scratch io bo rs payload := by
  obtain ⟨room,allFit,_⟩ := encode_measure_success_shape wf result
  have actual := measurement_loop_stores_one
    (items.base + BitVec.ofNat 64 io) (data.base + BitVec.ofNat 64 bo) scratch.base rs.size allFit i inside
  simp only [measureCallEvents, if_neg (Nat.not_lt_of_ge room), List.mem_append]
  exact Or.inr (Or.inl (Or.inr actual))

theorem EncodeMeasured.read_length {p : Placement} {s : CPU} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {payload : ByteArray}
    (measured : EncodeMeasured p s items data scratch out io bo rs payload)
    (wf : WellFormed rs payload) {lengths : Array Nat}
    (result : rlp_measure rs payload scratch.bytes = .ok lengths) (i : Nat) (inside : i < rs.size) :
    WordAt measured.computed.mem.read8 scratch.base (8 + 8 * i) (subtreeLength rs payload i) := by
  obtain ⟨_, _, allWritten⟩ := encode_measure_success_shape wf result
  exact measured.words i (by rw [allWritten]; omega) inside

#print axioms encode_measure_success_shape
#print axioms encode_measure_writes_length
#print axioms EncodeMeasured.read_length

end Rlp.RISCV64
