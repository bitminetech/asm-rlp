import RlpProofs.RISCV64.EncodeSizeSerialState
import RlpProofs.RISCV64.MeasureScratchHeader

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

private theorem header_inside {scratch : Region} {m : Crypto.Baseline.Memory}
    (sized : Sized m scratch) {addr : Addr} (inside : (Region.mk scratch.base 8).Contains addr) :
    scratch.Contains addr := by
  have len := sized.2.2.1
  change scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + 8 at inside
  change scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + scratch.bytes
  omega

private theorem header_unwritten {scratch : Region} {m : Crypto.Baseline.Memory}
    {rs : Array Record} {data : ByteArray} (sized : Sized m scratch) {addr : Addr}
    (inside : (Region.mk scratch.base 8).Contains addr) :
    ¬ writtenSlotRange scratch.base (measureCallCutoff rs data scratch.bytes) rs.size addr := by
  rintro ⟨i, low, high, lane, small, here⟩
  by_cases short : scratch.bytes < scratchSize rs.size
  · rw [measureCallCutoff, if_pos short] at low
    omega
  have fits := Nat.le_of_not_gt short
  have valid := sized.1
  have offsetSmall : 8 + 8 * i + lane < 2 ^ 64 := by
    unfold Region.Valid at valid
    unfold scratchSize at fits
    omega
  have noWrap : scratch.base.toNat + (8 + 8 * i + lane) < 2 ^ 64 := by
    unfold Region.Valid at valid
    unfold scratchSize at fits
    omega
  change scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + 8 at inside
  rw [here, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetSmall, Nat.mod_eq_of_lt noWrap] at inside
  omega

theorem encode_size_disclosure {state final : State} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {payload : ByteArray} {trace : List Rlp.Baseline.Event}
    (valid : (Call.encodeSize items data scratch out io bo rs payload).valid state.cpu.mem.read8)
    (result : (Call.encodeSize items data scratch out io bo rs payload).resultAt
      (target.memory final) (target.status final))
    (unchanged : ∀ a, scratch.Contains a →
      ¬writtenSlotRange scratch.base (measureCallCutoff rs payload scratch.bytes) rs.size a →
      final.cpu.mem.read8 a = state.cpu.mem.read8 a)
    (refusal : ∀ err, rlp_encode_size rs payload scratch.bytes = .error err →
      ∀ a, out.Contains a → final.cpu.mem.read8 a = state.cpu.mem.read8 a) :
    target.disclosures (.encodeSize items data scratch out io bo rs payload) state final trace := by
  have sized : Sized state.cpu.mem.read8 scratch := valid.1.2.2.2
  refine ⟨result, fun a within => unchanged a (header_inside sized within) (header_unwritten sized within), ?_⟩
  intro nz a within
  cases eval : rlp_encode_size rs payload scratch.bytes with
  | error err => exact refusal err eval a within
  | ok expected =>
    rw [Call.resultAt, eval] at result
    exact False.elim (nz (show target.status final = 0 ∧ WordAt (target.memory final) out.base 0 expected from result).1)

#print axioms encode_size_disclosure

end Rlp.RISCV64
