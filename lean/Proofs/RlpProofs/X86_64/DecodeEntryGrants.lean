import RlpProofs.X86_64.DecodeEntry
import RlpProofs.LayoutTransport

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

theorem decode_header_grants
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) place authority before) :
    (∀ k ∈ [8, 16], permits authority ⟨.read, encoded.base + BitVec.ofNat 64 k, 8⟩ = true) ∧
      permits authority ⟨.read, items.base, 8⟩ = true := by
  have valid := entry.2.1
  have grant := entry.2.2.1.2.2.2.2.2.2.2.1
  have full : 24 ≤ encoded.bytes := by
    have lo := valid.1.1.2.1
    have hi := valid.1.1.2.2.2.1
    omega
  refine ⟨?_, ?_⟩
  · intro k slot
    apply permits_of_lanes
    intro lane inside
    apply grant
    left
    left
    change (Region.mk encoded.base 24).Contains _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply code_address
    · have bound : encoded.base.toNat + encoded.bytes ≤ 2 ^ 64 := valid.1.1.1.1
      change encoded.base.toNat + 24 ≤ 2 ^ 64
      omega
    · change k + lane < 24
      simp only [List.mem_cons, List.not_mem_nil, or_false] at slot
      rcases slot with rfl | rfl <;> omega
  · apply permits_of_lanes
    intro lane inside
    apply grant
    exact .inr (.inl (code_address (code := Region.mk items.base 8) (by
      have bound : items.base.toNat + items.bytes ≤ 2 ^ 64 := valid.2.1
      have size := valid.2.2.2.1
      change items.base.toNat + 8 ≤ 2 ^ 64
      omega) inside))

theorem decode_entry_args
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) place authority before) :
    before.regs.get .rdi = encoded.base ∧ before.regs.get .rsi = items.base := by
  simpa [Call.argumentPointers] using entry.2.2.2.2.arguments

end Rlp.X86_64
