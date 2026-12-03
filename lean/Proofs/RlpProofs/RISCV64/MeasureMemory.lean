import RlpProofs.RISCV64.MeasureRecordValue
import RlpProofs.RISCV64.MeasureStore
import Proofs.ARM64.ImportedZeroPad

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Rlp.Reference Rlp.Layout
open Crypto.ARM64.Imported (read8_of_cell write64_cells_outside)

def cellAt (scratch : Addr) (i : Nat) : Addr :=
  scratch + BitVec.ofNat 64 (8 + 8 * i)

private theorem writtenByte {m : Arm64.Memory} {a base : Addr} {v : Addr}
    (outside : 8 ≤ (a - base).toNat) :
    (m.write64 base v).read8 a = m.read8 a :=
  read8_of_cell a (write64_cells_outside m base a v outside)

private theorem otherSlot {scratch : Addr} {i j limit lane : Nat} (less : i < j)
    (hi : j < limit) (fits : 8 + 8 * limit < 2^64) (byte : lane < 8) :
    8 ≤ (scratch + BitVec.ofNat 64 (8 + 8 * j + lane) - cellAt scratch i).toNat := by
  have difference : scratch + BitVec.ofNat 64 (8 + 8 * j + lane) - cellAt scratch i =
      BitVec.ofNat 64 (8 * (j - i) + lane) := by
    have index : 8 + 8 * j + lane = (8 + 8 * i) + (8 * (j - i) + lane) := by omega
    rw [index, BitVec.ofNat_add, ← BitVec.add_assoc, cellAt]
    rw [BitVec.add_comm _ (BitVec.ofNat 64 (8 * (j - i) + lane)), BitVec.add_sub_cancel]
  rw [difference, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (j - i) + lane < 2^64)]
  omega

/-- Scratch storage writes exactly one eight-byte slot. Bytes later in the
    reverse pipeline keep their original contents. -/
theorem extend_suffix {before after : CPU} {scratch : Addr} {rs : Array Record} {data : ByteArray}
    {i : Nat} (fits : scratchSize rs.size < 2^64)
    (later : MeasuredSuffix before scratch rs data (i + 1))
    (newWord : WordAt after.mem.read8 scratch (8 + 8 * i) (subtreeLength rs data i))
    (memory : after.mem = before.mem.write64 (cellAt scratch i) (BitVec.ofNat 64 (subtreeLength rs data i))) :
    MeasuredSuffix after scratch rs data i := by
  intro j first lower
  by_cases equal : j = i
  · simpa [equal] using newWord
  · have greater : i < j := by omega
    have old := later j (by omega) lower
    refine ⟨old.1, fun lane => ?_⟩
    rw [memory, writtenByte (otherSlot greater lower fits lane.isLt)]
    exact old.2 lane

/-- Every byte of the immutable arrays lies outside each scratch store, including
    intentionally overlapping read-only item and data buffers. -/
structure MeasureDataFrame (items bytes scratch : Addr) (rs : Array Record) (data : ByteArray) : Prop where
  record : ∀ i < rs.size, ∀ j < rs.size,
    ∀ lane < 32, 8 ≤ (items + BitVec.ofNat 64 (32 * j + lane) - cellAt scratch i).toNat
  payload : ∀ i < rs.size, ∀ lane < data.size,
    8 ≤ (bytes + BitVec.ofNat 64 lane - cellAt scratch i).toNat

private theorem preserveWord {m : Arm64.Memory} {slot base : Addr} {offset value : Nat} {v : Addr}
    (word : WordAt m.read8 base offset value)
    (outside : ∀ lane : Fin 8, 8 ≤ (base + BitVec.ofNat 64 (offset + lane.val) - slot).toNat) :
    WordAt (m.write64 slot v).read8 base offset value := by
  exact ⟨word.1, fun lane => (writtenByte (outside lane)).trans (word.2 lane)⟩

theorem measure_data_kept {s : CPU} {items bytes scratch : Addr} {rs : Array Record} {data : ByteArray}
    {i value : Nat} (frame : MeasureDataFrame items bytes scratch rs data) (inside : i < rs.size)
    (table : MeasureItems s items rs) (samples : BytesAt s.mem.read8 bytes 0 data) :
    let out := s.write (s.mem.write64 (cellAt scratch i) (BitVec.ofNat 64 value))
    MeasureItems out items rs ∧ BytesAt out.mem.read8 bytes 0 data := by
  constructor
  · intro j valid
    obtain ⟨kind, offset, count, span⟩ := table j valid
    refine ⟨preserveWord kind ?_, preserveWord offset ?_, preserveWord count ?_, preserveWord span ?_⟩
    · intro lane
      exact frame.record i inside j valid lane.val (by have := lane.isLt; omega)
    · intro lane
      rw [Nat.add_assoc]
      exact frame.record i inside j valid (8 + lane.val) (by have := lane.isLt; omega)
    · intro lane
      rw [Nat.add_assoc]
      exact frame.record i inside j valid (16 + lane.val) (by have := lane.isLt; omega)
    · intro lane
      rw [Nat.add_assoc]
      exact frame.record i inside j valid (24 + lane.val) (by have := lane.isLt; omega)
  · intro lane
    change (s.mem.write64 _ _).read8 (bytes + BitVec.ofNat 64 (0 + lane.val)) = _
    rw [writtenByte (by simpa using frame.payload i inside lane.val lane.isLt)]
    exact samples lane

#print axioms extend_suffix
#print axioms measure_data_kept

end Rlp.RISCV64
