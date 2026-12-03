import RlpProofs.ARM64.EncodePayloadBytes
import Proofs.ARM64.ImportedMemory

namespace Rlp.ARM64
open Rlp.Layout Crypto.ARM64.Imported

/-- The observable memory effect of a native contiguous write fragment. -/
structure ByteDelta (before after : Arm64.Memory) (dest : Addr) (written : ByteArray) : Prop where
  bytes : BytesAt after.read8 dest 0 written
  frame : ∀ a, (∀ i < written.size, a ≠ dest + BitVec.ofNat 64 i) → after.read8 a = before.read8 a

theorem ByteDelta.byte (memory : Arm64.Memory) (dest : Addr) (byte : UInt8) :
    ByteDelta memory (memory.write8 dest byte.toBitVec) dest ⟨#[byte]⟩ := by
  constructor
  · intro index
    have h : index.val = 0 := by
      have below : index.val < 1 := index.isLt
      omega
    change (memory.write8 dest byte.toBitVec).read8 (dest + BitVec.ofNat 64 (0 + index.val)) = _
    simp [h]
    rfl
  · intro a outside
    rw [read8_write8, if_neg]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by change 0 < 1; decide)

private theorem distinct_lanes (dest : Addr) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (diff : i ≠ j) : dest + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j := by
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj dest).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same
  exact diff same

/-- Adjacent native write fragments compose to one exact byte delta. -/
theorem ByteDelta.append {initial mid final : Arm64.Memory} {dest : Addr} {pre post : ByteArray}
    (lead : ByteDelta initial mid dest pre)
    (tail : ByteDelta mid final (dest + BitVec.ofNat 64 pre.size) post)
    (fit : pre.size + post.size < 2^64) :
    ByteDelta initial final dest (pre ++ post) := by
  constructor
  · intro index
    obtain ⟨i, bound⟩ := index
    have inside : i < pre.size + post.size := by simpa only [ByteArray.size_append] using bound
    simp only [Nat.zero_add, Fin.val_mk]
    by_cases early : i < pre.size
    · have kept := tail.frame (dest + BitVec.ofNat 64 i) (by
        intro other suffix
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact distinct_lanes dest (by omega) (by omega) (by omega))
      rw [kept, ByteArray.getElem_append_left early]
      simpa only [Nat.zero_add, Fin.val_mk] using lead.bytes ⟨i, early⟩
    · let j := i - pre.size
      have remaining : j < post.size := by dsimp [j]; omega
      have sum : pre.size + j = i := by dsimp [j]; omega
      have lane := tail.bytes ⟨j, remaining⟩
      simp only [Nat.zero_add, Fin.val_mk] at lane
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sum] at lane
      rw [ByteArray.getElem_append_right (by omega : pre.size ≤ i)]
      exact lane
  · intro a outside
    have hole (i : Nat) (inside : i < pre.size + post.size) : a ≠ dest + BitVec.ofNat 64 i :=
      outside i (by rwa [ByteArray.size_append])
    exact (tail.frame a (fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hole _ (by omega))).trans
      (lead.frame a (fun i hi => hole i (by omega)))

end Rlp.ARM64
