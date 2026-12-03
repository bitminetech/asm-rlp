import RlpProofs.ARM64.DecodePair
import Proofs.ARM64.ImportedPaddingSuffix

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Crypto.ARM64.Imported

/-- Word stores indexed relative to the independently sized items allocation.
The numeric offsets make the disjointness of fields explicit. -/
def putWord (m : Arm64.Memory) (base : Addr) (off value : Nat) : Arm64.Memory :=
  m.write64 (base+BitVec.ofNat 64 off) (BitVec.ofNat 64 value)

theorem putWord_at (m : Arm64.Memory) (base : Addr) (off value : Nat) (fits : value < 2^64) :
    WordAt (putWord m base off value).read8 base off value :=
  Rlp.Layout.write_word_at m base off value fits

theorem putWord_untouched (m : Arm64.Memory) (base : Addr) {off atByte : Nat} (value : Nat)
    (writeFits : off+8 ≤ 2^64) (byteFits : atByte < 2^64) (apart : atByte < off ∨ off+8 ≤ atByte) :
    (putWord m base off value).read8 (base+BitVec.ofNat 64 atByte) =
      m.read8 (base+BitVec.ofNat 64 atByte) := by
  apply read8_write64_outside_ne
  intro lane eq
  rw [BitVec.add_assoc,←BitVec.ofNat_add] at eq
  rw [BitVec.add_comm base (BitVec.ofNat 64 atByte),
    BitVec.add_comm base (BitVec.ofNat 64 (off+lane.val))] at eq
  have same := congrArg (fun w : Addr => (w-base).toNat) eq
  simp only [BitVec.add_sub_cancel,BitVec.toNat_ofNat] at same
  have li := lane.isLt
  rw [Nat.mod_eq_of_lt byteFits,Nat.mod_eq_of_lt (show off+lane.val < 2^64 by omega)] at same
  omega

theorem keepWord (m : Arm64.Memory) (base : Addr) {older newer oldValue newValue : Nat}
    (before : WordAt m.read8 base older oldValue) (oldFits : older+8 ≤ 2^64)
    (newFits : newer+8 ≤ 2^64) (apart : older+8 ≤ newer ∨ newer+8 ≤ older) :
    WordAt (putWord m base newer newValue).read8 base older oldValue := by
  refine ⟨before.1,fun i => ?_⟩
  rw [putWord_untouched _ _ _ newFits (by have := i.isLt; omega) (by have := i.isLt; omega)]
  exact before.2 i

def storeRecord (m : Arm64.Memory) (base : Addr) (off : Nat) (r : Record) : Arm64.Memory :=
  let kind := if r.kind = .bytes then 1 else 2
  let m := putWord m base off kind
  let m := putWord m base (off+8) r.offset
  let m := putWord m base (off+16) r.length
  putWord m base (off+24) r.items

/-- The stored kind, payload start, length and subtree count or open-list
backlink have their exact ABI byte layout. -/
theorem storeRecord_at (m : Arm64.Memory) (base : Addr) (off : Nat) (r : Record)
    (extent : off+32 ≤ 2^64) (start : r.offset < 2^64) (len : r.length < 2^64)
    (items : r.items < 2^64) : RecordAt (storeRecord m base off r).read8 base off r := by
  unfold storeRecord RecordAt
  refine ⟨?_,?_,?_,?_⟩
  · apply keepWord _ _ _ (by omega) (by omega) (by omega)
    apply keepWord _ _ _ (by omega) (by omega) (by omega)
    apply keepWord _ _ _ (by omega) (by omega) (by omega)
    exact putWord_at _ _ _ _ (by split <;> decide)
  · apply keepWord _ _ _ (by omega) (by omega) (by omega)
    apply keepWord _ _ _ (by omega) (by omega) (by omega)
    exact putWord_at _ _ _ _ start
  · apply keepWord _ _ _ (by omega) (by omega) (by omega)
    exact putWord_at _ _ _ _ len
  · exact putWord_at _ _ _ _ items

theorem storeRecord_keep (m : Arm64.Memory) (base : Addr) {old off : Nat} {previous : Record} (r : Record)
    (extent : off+32 ≤ 2^64) (earlier : old+32 ≤ off) (valid : RecordAt m.read8 base old previous) :
    RecordAt (storeRecord m base off r).read8 base old previous := by
  have field (pos value : Nat) (inside : pos+8 ≤ off) (atWord : WordAt m.read8 base pos value) :
      WordAt (storeRecord m base off r).read8 base pos value := by
    unfold storeRecord
    repeat' apply keepWord _ _ _ (by omega) (by omega) (by omega)
    exact atWord
  exact ⟨field _ _ (by omega) valid.1,field _ _ (by omega) valid.2.1,
    field _ _ (by omega) valid.2.2.1,field _ _ (by omega) valid.2.2.2⟩

/-- A pair of native STP stores implements the four consecutive layout words. -/
theorem storeRecord_pairs (m : Arm64.Memory) (base : Addr) (off : Nat) (r : Record) :
    storeRecord m base off r =
      writePair (writePair m (base+BitVec.ofNat 64 off)
        (if r.kind = .bytes then 1 else 2) (BitVec.ofNat 64 r.offset))
        ((base+BitVec.ofNat 64 off)+16) (BitVec.ofNat 64 r.length) (BitVec.ofNat 64 r.items) := by
  cases h : r.kind <;> simp [storeRecord,putWord,writePair,h,BitVec.ofNat_add,BitVec.add_assoc]

end Rlp.ARM64
