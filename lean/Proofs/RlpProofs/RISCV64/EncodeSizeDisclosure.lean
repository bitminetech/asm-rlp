import RlpProofs.RISCV64.EncodeSizeSerialState
import RlpProofs.RISCV64.EncodeScratchBounds

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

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
  refine ⟨result, fun a within => unchanged a (sized_header_inside sized within) (encode_scratch_header_unwritten sized within), ?_⟩
  intro nz a within
  cases eval : rlp_encode_size rs payload scratch.bytes with
  | error err => exact refusal err eval a within
  | ok expected =>
    rw [Call.resultAt, eval] at result
    exact False.elim (nz (show target.status final = 0 ∧ WordAt (target.memory final) out.base 0 expected from result).1)

#print axioms encode_size_disclosure

end Rlp.RISCV64
