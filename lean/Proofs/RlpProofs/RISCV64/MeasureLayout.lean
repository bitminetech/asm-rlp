import RlpProofs.RISCV64.MeasureMemory
import RlpProofs.RISCV64.Target

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Reference Rlp.Layout

private theorem regionByte {r : Region} {j : Nat} (valid : r.Valid) (inside : j < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 j) := by
  unfold Region.Contains
  have room := valid
  unfold Region.Valid at room
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + j < 2^64 by omega)]
  omega

private theorem wordOffset {m : Crypto.Baseline.Memory} {base : Addr} {off delta value : Nat}
    (word : WordAt m base (off + delta) value) :
    WordAt m (base + BitVec.ofNat 64 off) delta value := by
  refine ⟨word.1, fun i => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact word.2 i

theorem measure_args_from_layout {s : CPU} {ir br scratch : Region} {ioff boff : Nat}
    {rs : Array Record} {data : ByteArray}
    (items : ItemsAt s.mem.read8 ir ioff rs) (payload : ByteListAt s.mem.read8 br boff data)
    (validScratch : scratch.Valid) (enough : scratchSize rs.size ≤ scratch.bytes)
    (itemsApart : scratch.Disjoint ir) (bytesApart : scratch.Disjoint br) :
    let itemsBase := ir.base + BitVec.ofNat 64 ioff
    let dataBase := br.base + BitVec.ofNat 64 boff
    MeasureItems s itemsBase rs ∧ BytesAt s.mem.read8 dataBase 0 data ∧
      MeasureDataFrame itemsBase dataBase scratch.base rs data := by
  have recordFits := items.1.2.2.2.1
  have byteFits := payload.1.2.2.2.1
  have recordValid := items.1.1.1
  have bytesValid := payload.1.1.1
  have nonalias (r : Region) (disjoint : scratch.Disjoint r) (a : Addr)
      (inRegion : r.Contains a) {i : Nat} (inside : i < rs.size) :
      8 ≤ (a - cellAt scratch.base i).toNat := by
    by_contra outside
    let lane := (a - cellAt scratch.base i).toNat
    have atSlot : a = cellAt scratch.base i + BitVec.ofNat 64 lane := by
      change a = cellAt scratch.base i + BitVec.ofNat 64 (a - cellAt scratch.base i).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have bounded : 8 + 8 * i + lane < scratch.bytes := by
      unfold scratchSize at enough
      omega
    have within : scratch.Contains a := by
      rw [atSlot, cellAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact regionByte validScratch bounded
    exact disjoint a ⟨within, inRegion⟩
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
  · intro j inside
    obtain ⟨kind, offset, length, span⟩ := items.2 ⟨j, inside⟩
    have cell : rs[j] = recordAt rs j := by simp [recordAt, Array.getElem?_eq_getElem inside]
    simp only [cell] at kind offset length span
    refine ⟨wordOffset kind, ?_, ?_, ?_⟩
    · apply wordOffset
      simpa only [Nat.add_assoc] using offset
    · apply wordOffset
      simpa only [Nat.add_assoc] using length
    · apply wordOffset
      simpa only [Nat.add_assoc] using span
  · intro lane
    rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact payload.2 lane
  · intro i inside j atIndex lane validLane
    apply nonalias ir itemsApart _ _ inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact regionByte recordValid (by omega)
  · intro i inside lane inData
    apply nonalias br bytesApart _ _ inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact regionByte bytesValid (by omega)

#print axioms measure_args_from_layout

end Rlp.RISCV64
