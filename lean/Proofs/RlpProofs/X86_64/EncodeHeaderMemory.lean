import RlpProofs.X86_64.EncodeOutputHeader
import RlpProofs.LayoutTransport
import RlpProofs.Region

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout

def headerMemory (before : Mem) (output : Region) (root : Nat) : Mem :=
  (before.writeSize .q (output.base+8) 24).writeSize .q (output.base+16) (BitVec.ofNat 64 root)

private theorem distinct_header_lanes (base : Val) {i j : Nat}
    (different : i ≠ j) (smallI : i < 24) (smallJ : j < 24) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro eq
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at n
  exact different n

/-- The two native words establish the ABI offset/count fields. The
independent caller capacity word is still intact. -/
theorem headerMemory.words {before : Mem} {output : Region} {root : Nat}
    (sized : Sized before.read output) (fits : root < wordLimit) :
    Sized (headerMemory before output root).read output ∧
      WordAt (headerMemory before output root).read output.base 8 24 ∧
      WordAt (headerMemory before output root).read output.base 16 root := by
  let m := before.writeSize .q (output.base+8) 24
  let n := m.writeSize .q (output.base+16) (BitVec.ofNat 64 root)
  have distinct (off lane start k : Nat) (lo : off+lane < start) (hi : start+k < 24) :
      output.base + BitVec.ofNat 64 (off+lane) ≠ output.base + BitVec.ofNat 64 start + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact distinct_header_lanes _ (by omega) (by omega) hi
  refine ⟨⟨sized.1, sized.2.1, sized.2.2.1, sized.2.2.2.1, ?_⟩, ⟨by decide, ?_⟩,
    write_word_at m output.base 16 root fits⟩
  · intro i
    have lane := i.isLt
    change n.read (output.base + BitVec.ofNat 64 (0+i.val)) = _
    have first : n.read (output.base + BitVec.ofNat 64 (0+i.val)) =
        m.read (output.base + BitVec.ofNat 64 (0+i.val)) := by
      apply writeN_frame
      intro j hj
      change j < 8 at hj
      exact Ne.symm (distinct 0 i.val 16 j (by omega) (by omega))
    have second : m.read (output.base + BitVec.ofNat 64 (0+i.val)) =
        before.read (output.base + BitVec.ofNat 64 (0+i.val)) := by
      apply writeN_frame
      intro j hj
      change j < 8 at hj
      exact Ne.symm (distinct 0 i.val 8 j (by omega) (by omega))
    exact first.trans (second.trans (sized.2.2.2.2 i))
  · intro i
    have lane := i.isLt
    change n.read (output.base + BitVec.ofNat 64 (8+i.val)) = _
    have first : n.read (output.base + BitVec.ofNat 64 (8+i.val)) =
        m.read (output.base + BitVec.ofNat 64 (8+i.val)) := by
      apply writeN_frame
      intro j hj
      change j < 8 at hj
      exact Ne.symm (distinct 8 i.val 16 j (by omega) (by omega))
    exact first.trans ((write_word_at before output.base 8 24 (by decide)).2 i)

/-- Each byte in the header and wire extent lies inside the exact published
output range. The capacity word and unused output room lie outside it. -/
theorem encodedWrite_lane {output : Region} {root off : Nat} (valid : output.Valid)
    (fits : 24 + root ≤ output.bytes) (low : 8 ≤ off) (high : off < 24+root) :
    (Region.mk (output.base+8) (16+root)).Contains (output.base + BitVec.ofNat 64 off) := by
  have region := (subregion (start := 8) (len := 16+root) valid (by omega) (by omega)).1
  have lane := code_address region (show off-8 < 16+root by omega)
  change (Region.mk (output.base+8) (16+root)).Contains
    (output.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (off-8)) at lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8+(off-8) = off by omega] at lane
  exact lane

theorem headerMemory.frame_exact {before : Mem} {output : Region} {root : Nat}
    (valid : output.Valid) (fits : 24+root ≤ output.bytes) {a : Val}
    (away : ¬ (Region.mk (output.base+8) (16+root)).Contains a) :
    (headerMemory before output root).read a = before.read a := by
  have apart (off j : Nat) (low : 8 ≤ off) (h : off+j < 24) :
      a ≠ output.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    intro eq
    exact away (eq.symm ▸ encodedWrite_lane valid fits (by omega) (by omega))
  change ((before.writeN (output.base+8) 24 8).writeN (output.base+16)
    (BitVec.ofNat 64 root) 8).read a = before.read a
  exact (writeN_frame _ _ _ _ _ (fun j hj => Ne.symm (apart 16 j (by omega) (by omega)))).trans
    (writeN_frame _ _ _ _ _ (fun j hj => Ne.symm (apart 8 j (by omega) (by omega))))

theorem encodedWrite_inside {output : Region} {root : Nat} (valid : output.Valid)
    (fits : 24+root ≤ output.bytes) {a : Val}
    (inside : (Region.mk (output.base+8) (16+root)).Contains a) : output.Contains a :=
  (subregion (start := 8) (len := 16+root) valid (by omega) (by omega)).2 a inside

theorem headerMemory.frame {before : Mem} {output : Region} {root : Nat}
    (valid : output.Valid) (fits : 24 ≤ output.bytes) {a : Val} (away : ¬ output.Contains a) :
    (headerMemory before output root).read a = before.read a := by
  have apart (off j : Nat) (h : off+j < 24) : a ≠ output.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    intro eq
    exact away (eq.symm ▸ code_address valid (by omega))
  change ((before.writeN (output.base+8) 24 8).writeN (output.base+16)
    (BitVec.ofNat 64 root) 8).read a = before.read a
  exact (writeN_frame _ _ _ _ _ (fun j hj => Ne.symm (apart 16 j (by omega)))).trans
    (writeN_frame _ _ _ _ _ (fun j hj => Ne.symm (apart 8 j (by omega))))

end Rlp.X86_64
