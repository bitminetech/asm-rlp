import RlpProofs.ARM64.DecodeWire
import RlpProofs.ARM64.DecodeTable
import RlpProofs.ARM64.MeasureLoop

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported

/-- The loop continues to own its wire and record allocation after every
record write. The size word stays initialized even on error. -/
structure DecodeArena (P : Addr → Prop) (m : Arm64.Memory) (source : Addr) (input : ByteArray) (items : Region) : Prop where
  size : Sized m.read8 items
  wire : BytesAt m.read8 source 0 input
  wireRead : ∀ i, i < input.size → m.canRead (source+BitVec.ofNat 64 i) 1 = true
  wireOwned : ∀ i, i < input.size → P (source+BitVec.ofNat 64 i)
  wireApart : ∀ i, i < input.size → ¬items.Contains (source+BitVec.ofNat 64 i)
  read : ∀ a, items.Contains a → m.canRead a 1 = true
  write : ∀ a, items.Contains a → m.canWrite a 1 = true
  owned : ∀ a, items.Contains a → P a

theorem decode_arena_of_entry {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {a : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p a s) :
    DecodeArena (p.footprint (.decode encoded items off input)) s.mem (encoded.base+BitVec.ofNat 64 off) input items := by
  obtain ⟨bytes,range⟩ := decode_wire_of_entry entry
  obtain ⟨_,⟨layout,sized⟩,place,_,native⟩ := entry
  have aitems (x : Addr) (inc : items.Contains x) := place.2.2.2.2.2.2.2.2 x
    (Or.inr ⟨items,by simp [Call.mutableRegions],inc⟩)
  refine ⟨sized,bytes,fun i h => (range i h).2.1,fun i h => (range i h).1,?_,
    fun x h => native.readable x (aitems x h).1,fun x h => native.writable x (aitems x h).2,
    fun x h => ⟨items,by simp [Call.mutableRegions,Call.inputs],h⟩⟩
  intro i hi overlap
  have disjoint := place.2.2.2.2.2.1.2 items (by simp [Call.mutableRegions]) encoded (by simp [Call.inputs])
  have fitted := layout.1.2.2.2.1
  have valid := layout.1.1.1
  apply disjoint _ ⟨overlap,?_⟩
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem DecodeArena.readWord {P m source bytes items} (h : DecodeArena P m source bytes items)
    {off : Nat} (fits : off+8 ≤ items.bytes) : m.canRead (items.base+BitVec.ofNat 64 off) 8 = true :=
  caller_region_read m items h.size.1 h.read off 8 fits

theorem DecodeArena.writeWord {P m source bytes items} (h : DecodeArena P m source bytes items)
    {off : Nat} (fits : off+8 ≤ items.bytes) : m.canWrite (items.base+BitVec.ofNat 64 off) 8 = true :=
  caller_region_write m items h.size.1 h.write off 8 fits

theorem DecodeArena.ownedWord {P m source bytes items} (h : DecodeArena P m source bytes items)
    {off : Nat} (fits : off+8 ≤ items.bytes) (lane : Nat) (bound : lane < 8) :
    P (items.base+BitVec.ofNat 64 off+BitVec.ofNat 64 lane) := by
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  exact h.owned _ (caller_region_contains_offset _ h.size.1 _ (by omega))

theorem putWord_outside {items : Region} (valid : items.Valid) (m : Arm64.Memory) (off value : Nat)
    (bound : off+8 ≤ items.bytes) {addr : Addr} (apart : ¬items.Contains addr) :
    (putWord m items.base off value).read8 addr = m.read8 addr := by
  apply read8_write64_outside_ne
  intro i same
  apply apart
  rw [same,BitVec.add_assoc,←BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)

theorem DecodeArena.put {P m source input items} (h : DecodeArena P m source input items)
    {off : Nat} (value : Nat) (header : 8 ≤ off) (bound : off+8 ≤ items.bytes) :
    DecodeArena P (putWord m items.base off value) source input items := by
  obtain ⟨valid,aligned,sz,cap⟩ := h.size
  have limit : items.bytes < 2^64 := cap.1
  refine ⟨⟨valid,aligned,sz,keepWord _ _ cap (by omega) (by omega) (by omega)⟩,?_,
    fun i hi => canRead_write64 _ _ _ _ _ (h.wireRead i hi), h.wireOwned,h.wireApart,
    fun a hi => canRead_write64 _ _ _ _ _ (h.read a hi),?_,h.owned⟩
  · intro i
    rw [Nat.zero_add,putWord_outside valid _ _ _ bound (h.wireApart i i.isLt)]
    simpa using h.wire i
  · intro a hi
    simpa [putWord,canWrite_write64] using h.write a hi

theorem DecodeArena.store {P m source input items} (h : DecodeArena P m source input items)
    {i : Nat} (r : Record) (room : slotOffset (i+1) ≤ items.bytes) :
    DecodeArena P (storeRecord m items.base (slotOffset i) r) source input items := by
  unfold storeRecord
  unfold slotOffset at *
  repeat' apply DecodeArena.put _ _ (by omega) (by omega)
  exact h

theorem storeRecord_outside {items : Region} (valid : items.Valid) (m : Arm64.Memory) (i : Nat) (r : Record)
    (room : slotOffset (i+1) ≤ items.bytes) {addr : Addr} (apart : ¬items.Contains addr) :
    (storeRecord m items.base (slotOffset i) r).read8 addr = m.read8 addr := by
  unfold storeRecord slotOffset at *
  repeat' rw [putWord_outside valid _ _ _ (by omega) apart]

end Rlp.ARM64
