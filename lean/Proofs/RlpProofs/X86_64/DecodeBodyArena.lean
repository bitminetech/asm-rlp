import RlpProofs.X86_64.DecodeTransferRights
import RlpProofs.X86_64.DecodeStartWorld
import RlpProofs.Region

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem decode_wire_arena {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {auth : Authority} {initial s : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) p auth initial)
    (wire : ByteListAt s.mem.read encoded off input) (sized : Sized s.mem.read items) :
    ARM64.DecodeArena (fun _ => True) (decodeBytes s.mem) (encoded.base+BitVec.ofNat 64 off) input items ∧
    ∀ i, i < input.size →
      (decodeDataPlacement p).footprint (.decode encoded items off input) (encoded.base+BitVec.ofNat 64 off+BitVec.ofNat 64 i) ∧
      (Call.decode encoded items off input).inputReadable (encoded.base+BitVec.ofNat 64 off+BitVec.ofNat 64 i) := by
  obtain ⟨⟨size,_,_,fits,_,_⟩,bytes⟩ := wire
  have lanes (i : Nat) (bound : i < input.size) := by
    obtain ⟨valid,within⟩ := subregion size.1 fits (by omega : 0 < 1 * input.size)
    have inside := caller_region_contains_offset _ valid i (by change i < 1 * input.size; omega)
    exact And.intro inside (within _ inside)
  constructor
  · refine ⟨sized,?_,fun _ _ => rfl,fun _ _ => trivial,?_,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => trivial⟩
    · intro i
      rw [Nat.zero_add,BitVec.add_assoc,←BitVec.ofNat_add]
      exact bytes i
    · intro i hi owned
      have apart := entry.2.2.1.2.2.2.2.2.1.2 items (by simp [Call.mutableRegions]) encoded (by simp [Call.inputs])
      exact apart _ ⟨owned,(lanes i hi).2⟩
  · intro i hi
    exact ⟨⟨encoded,by simp [Call.inputs],(lanes i hi).2⟩,Or.inr (lanes i hi).1⟩

theorem decode_table_arena {encoded items : Region} {off : Nat} {input : ByteArray}
    (p : Placement) {s : Cpu} (size : Sized s.mem.read items) :
    RISCV64.DecodeOutputLoan (.decode encoded items off input) (decodeDataPlacement p) items := by
  refine ⟨?_⟩
  intro delta aligned room
  have valid := size.1
  have low := size.2.1
  have addr : (items.base + BitVec.ofNat 64 delta).toNat % 8 = 0 := by
    unfold Region.Valid at valid
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : delta < 2^64),
      Nat.mod_eq_of_lt (by omega : items.base.toNat+delta < 2^64)]
    omega
  have inside (j : Nat) (bound : j < 8) : items.Contains (items.base+BitVec.ofNat 64 delta+BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  have output (j : Nat) (bound : j < 8) : decodeOutputByte (.decode encoded items off input)
      (items.base+BitVec.ofNat 64 delta+BitVec.ofNat 64 j) :=
    ⟨items,by simp [Call.mutableRegions],inside j bound⟩
  exact ⟨⟨addr,fun j h => ⟨⟨items,by simp [Call.mutableRegions,Call.inputs],inside j h⟩,
    Or.inr (Or.inr (Or.inr (output j h)))⟩⟩,addr,fun j h => Or.inr (output j h)⟩

end Rlp.X86_64
