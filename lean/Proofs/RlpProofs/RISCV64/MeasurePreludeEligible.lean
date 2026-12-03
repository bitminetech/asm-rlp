import RlpProofs.RISCV64.MeasureWritten
import RlpProofs.RISCV64.MeasureOperands

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem measure_prelude_eligible {p : Rlp.Baseline.Placement}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (s : CPU) (r0 : s.reg 10#5 = items.base) (r1 : s.reg 11#5 = dataRegion.base)
    (r2 : s.reg 12#5 = scratch.base)
    (table : ItemsAt s.mem.read8 items itemsOff rs) (bytes : ByteListAt s.mem.read8 dataRegion dataOff data)
    (work : Sized s.mem.read8 scratch) :
    ∀ row ∈ positionRows s measurePrelude, ∀ a ∈ row.2.accesses row.1,
      EligibleRead (Call.measure items dataRegion scratch itemsOff dataOff rs data) p (fun _ => False) a := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have validInput (r : Region) (valid : r.Valid)
      (member : r ∈ c.inputs) (bytes : 24 ≤ r.bytes) (off : Nat) (within : off + 8 ≤ 24)
      :
      EligibleRead c p (fun _ => False) (.read (r.base + BitVec.ofNat 64 off) .double) := by
    have header : (Region.mk r.base 24).Valid := by
      unfold Region.Valid at valid ⊢
      dsimp only
      omega
    intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have headerByte := caller_region_contains_offset (Region.mk r.base 24) header (off + j) (by change j < 8 at bound; change off + j < 24; omega)
    apply Or.inl
    simp only [c, Call.inputReadable]
    simp only [c, Call.inputs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact Or.inl (Or.inl headerByte)
    · exact Or.inr (Or.inl headerByte)
  have ii : items ∈ c.inputs := by simp [c, Call.inputs]
  have jj : dataRegion ∈ c.inputs := by simp [c, Call.inputs]
  have fitItems : 24 ≤ items.bytes := by have h := table.1.2.1; have t := table.1.2.2.2.1; omega
  have fitBytes : 24 ≤ dataRegion.bytes := by have h := bytes.1.2.1; have t := bytes.1.2.2.2.1; omega
  have len : EligibleRead c p (fun _ => False) (.read (s.reg 10#5 + 16#64) .double) := by
    rw [r0]; exact validInput items table.1.1.1 ii fitItems 16 (by decide)
  have start : EligibleRead c p (fun _ => False) (.read (s.reg 10#5 + 8#64) .double) := by
    rw [r0]; exact validInput items table.1.1.1 ii fitItems 8 (by decide)
  have bytesStart : EligibleRead c p (fun _ => False) (.read (s.reg 11#5 + 8#64) .double) := by
    rw [r1]; exact validInput dataRegion bytes.1.1.1 jj fitBytes 8 (by decide)
  have scratchStart : EligibleRead c p (fun _ => False) (.read (s.reg 12#5) .double) := by
    rw [r2]
    intro j bound
    have header : (Region.mk scratch.base 8).Valid := by
      have h := work.1
      have count := work.2.2.1
      unfold Region.Valid at h ⊢
      dsimp only
      omega
    apply Or.inr; apply Or.inl
    exact caller_region_contains_offset (Region.mk scratch.base 8) header j bound
  intro row seen a member
  simp only [positionRows, measurePrelude, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] at member
  all_goals try (subst a; exact True.intro)
  all_goals
    rcases member with rfl | rfl
    · exact True.intro
    · simpa [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step] using (by assumption : EligibleRead c p (fun _ => False) _)

#print axioms measure_prelude_eligible

end Rlp.RISCV64
