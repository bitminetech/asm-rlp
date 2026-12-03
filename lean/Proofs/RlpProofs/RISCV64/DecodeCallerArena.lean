import RlpProofs.RISCV64.DecodeScanState
import RlpProofs.RISCV64.Target
import RlpProofs.Region

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Reference Rlp.Layout Rlp.Baseline

theorem decode_caller_wire {encoded items : Region} {off : Nat} {bytes : ByteArray} {p : Placement} {auth : Authority} {s : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s) :
    let source := encoded.base+BitVec.ofNat 64 off
    BytesAt s.cpu.mem.read8 source 0 bytes ∧ ∀ i, i < bytes.size →
      p.footprint (.decode encoded items off bytes) (source+BitVec.ofNat 64 i) ∧
      s.cpu.mem.canRead (source+BitVec.ofNat 64 i) 1 = true ∧
      (Call.decode encoded items off bytes).inputReadable (source+BitVec.ofNat 64 i) := by
  obtain ⟨_,⟨⟨part,values⟩,_⟩,place,_,native⟩ := entry
  obtain ⟨size,_,_,fits,_,_⟩ := part
  constructor
  · intro i
    rw [Nat.zero_add,BitVec.add_assoc,←BitVec.ofNat_add]
    exact values i
  · intro i hi
    obtain ⟨valid,within⟩ := subregion size.1 fits (by omega : 0 < 1*bytes.size)
    have inside := caller_region_contains_offset _ valid i (by change i < 1*bytes.size; omega)
    have publicRead : (Call.decode encoded items off bytes).inputReadable
        ((encoded.base+BitVec.ofNat 64 off)+BitVec.ofNat 64 i) := .inr inside
    exact ⟨⟨encoded,by simp [Call.inputs],within _ inside⟩,
      native.readableBytes _ (.inl publicRead) (place.2.2.2.2.2.2.2.1 _ (.inl publicRead)),publicRead⟩

theorem decode_caller_arena {encoded items : Region} {off : Nat} {bytes : ByteArray} {p : Placement} {auth : Authority} {s : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p auth s) :
    ARM64.DecodeArena (p.footprint (.decode encoded items off bytes)) s.cpu.mem
      (encoded.base+BitVec.ofNat 64 off) bytes items := by
  obtain ⟨wire,range⟩ := decode_caller_wire entry
  obtain ⟨_,⟨layout,sized⟩,place,_,native⟩ := entry
  have loan (x : Addr) (hx : items.Contains x) : ∃ r ∈ (Call.decode encoded items off bytes).mutableRegions, r.Contains x :=
    ⟨items,by simp [Call.mutableRegions],hx⟩
  have grant (x : Addr) (hx : items.Contains x) := place.2.2.2.2.2.2.2.2 x (.inr (loan x hx))
  refine ⟨sized,wire,fun i h => (range i h).2.1,fun i h => (range i h).1,?_,
    fun x h => native.readableBytes _ (.inr (.inr (.inr (loan x h)))) (grant x h).1,
    fun x h => native.writableBytes _ (.inr (loan x h)) (grant x h).2,
    fun x h => ⟨items,by simp [Call.mutableRegions,Call.inputs],h⟩⟩
  intro i hi overlap
  have disjoint := place.2.2.2.2.2.1.2 items (by simp [Call.mutableRegions]) encoded (by simp [Call.inputs])
  have fits := layout.1.2.2.2.1
  apply disjoint _ ⟨overlap,?_⟩
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  exact caller_region_contains_offset _ layout.1.1.1 _ (by omega)

end Rlp.RISCV64
