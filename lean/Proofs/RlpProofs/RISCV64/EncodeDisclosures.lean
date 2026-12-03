import RlpProofs.RISCV64.EncodeScratchBounds
import Proofs.ARM64.ImportedCallerEntry

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Layout Rlp.Reference

private theorem published_output_bytes {out : Region} {payload : ByteArray} {a : Addr}
    {m : Crypto.Baseline.Memory} (layout : ByteListAt m out 24 payload)
    (outside : ¬(Region.mk (out.base + 8#64) (16 + payload.size)).Contains a) :
    (∀ j < 16, a ≠ out.base + BitVec.ofNat 64 (8 + j)) ∧
      (∀ j < payload.size, a ≠ out.base + 24#64 + BitVec.ofNat 64 j) := by
  let published := Region.mk (out.base + 8#64) (16 + payload.size)
  have limit := layout.1.2.2.2.1
  have room := layout.1.1.1
  have valid : published.Valid := by
    change (out.base + 8#64).toNat + (16 + payload.size) ≤ 2^64
    rw [BitVec.toNat_add]
    change (out.base.toNat + 8) % (2^64) + (16 + payload.size) ≤ _
    unfold Region.Valid at room
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · intro j hj eq
    apply outside
    have loc : a = published.base + BitVec.ofNat 64 j := by
      rw [eq, BitVec.ofNat_add, BitVec.add_assoc]
    rw [loc]
    exact caller_region_contains_offset published valid j (by change j < 16 + payload.size; omega)
  · intro j hj eq
    apply outside
    have loc : a = published.base + BitVec.ofNat 64 (16 + j) := by
      rw [eq, BitVec.ofNat_add]
      change out.base + 24#64 + BitVec.ofNat 64 j = out.base + 8#64 + (16#64 + BitVec.ofNat 64 j)
      rw [← BitVec.add_assoc (out.base + 8#64), BitVec.add_assoc out.base 8#64]; rfl
    rw [loc]
    exact caller_region_contains_offset published valid (16 + j)
      (by change 16 + j < 16 + payload.size; omega)

theorem encode_disclosures {before after : State} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray} {trace : List Rlp.Baseline.Event}
    (valid : (Call.encode items data scratch out io bo rs bytes).valid before.cpu.mem.read8)
    (result : (Call.encode items data scratch out io bo rs bytes).resultAt
      (target.memory after) (target.status after))
    (scratchFrame : ∀ a, scratch.Contains a →
      ¬writtenSlotRange scratch.base (measureCallCutoff rs bytes scratch.bytes) rs.size a →
      after.cpu.mem.read8 a = before.cpu.mem.read8 a)
    (failed : ∀ err, rlp_encode rs bytes scratch.bytes out.bytes = .error err →
      ∀ a, out.Contains a → after.cpu.mem.read8 a = before.cpu.mem.read8 a)
    (emitted : ∀ payload, rlp_encode rs bytes scratch.bytes out.bytes = .ok payload →
      ∀ a, out.Contains a → (∀ j < 16, a ≠ out.base + BitVec.ofNat 64 (8 + j)) →
        (∀ j < payload.size, a ≠ out.base + 24#64 + BitVec.ofNat 64 j) →
        after.cpu.mem.read8 a = before.cpu.mem.read8 a) :
    target.disclosures (.encode items data scratch out io bo rs bytes) before after trace := by
  have scratchSizeHeader : Sized before.cpu.mem.read8 scratch := valid.1.2.2.2
  have outputHeader : Sized before.cpu.mem.read8 out := valid.2
  refine ⟨result, fun a header => scratchFrame a (sized_header_inside scratchSizeHeader header)
    (encode_scratch_header_unwritten scratchSizeHeader header), ?_⟩
  cases outcome : rlp_encode rs bytes scratch.bytes out.bytes with
  | error error =>
    exact ⟨fun a header => failed error outcome a (sized_header_inside outputHeader header), failed error outcome⟩
  | ok payload =>
    have layout : ByteListAt (target.memory after) out 24 payload :=
      (show target.status after = 0 ∧ ByteListAt (target.memory after) out 24 payload from by
        simpa only [Call.resultAt, outcome] using result).2
    have frame (a : Addr) (inside : out.Contains a)
        (outside : ¬(Region.mk (out.base + 8#64) (16 + payload.size)).Contains a) :
        after.cpu.mem.read8 a = before.cpu.mem.read8 a := by
      obtain ⟨metadata, wire⟩ := published_output_bytes layout outside
      exact emitted payload outcome a inside metadata wire
    refine ⟨?_, frame⟩
    intro a header
    apply frame a (sized_header_inside outputHeader header)
    intro written
    have lo := written.1
    have hi := header.2
    change (out.base + 8#64).toNat ≤ a.toNat at lo
    change a.toNat < out.base.toNat + 8 at hi
    have limit := layout.1.2.2.2.1
    have room := outputHeader.1
    unfold Region.Valid at room
    rw [BitVec.toNat_add] at lo
    change (out.base.toNat + 8) % (2^64) ≤ a.toNat at lo
    rw [Nat.mod_eq_of_lt (by omega)] at lo
    omega

#print axioms encode_disclosures

end Rlp.RISCV64
