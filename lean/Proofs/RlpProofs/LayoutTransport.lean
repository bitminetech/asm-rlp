import RlpReference.Layout

namespace Rlp.Layout
open Crypto.Baseline Rlp.Reference

private theorem regionByte (r : Region) (valid : r.Valid) (i : Nat) (inside : i < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have sum : r.base.toNat + i < 2^64 := by unfold Region.Valid at valid; omega
  have small : i < 2^64 := by omega
  simp [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt sum,inside]

/-- Agreement within one borrowed region transfers every word and byte array
whose underlying layout fits the independently granted extent. -/
def RegionAgrees (r : Region) (a b : Memory) : Prop := ∀ p, r.Contains p → a p = b p

private theorem word_transport {r : Region} {a b : Memory} {off value : Nat}
    (eq : RegionAgrees r a b) (valid : r.Valid) (fits : off+8 ≤ r.bytes)
    (word : WordAt a r.base off value) : WordAt b r.base off value := by
  refine ⟨word.1,fun k => ?_⟩
  rw [← eq _ (regionByte r valid _ (by have := k.isLt; omega))]
  exact word.2 k

private theorem bytes_transport {r : Region} {a b : Memory} {off : Nat} {data : ByteArray}
    (eq : RegionAgrees r a b) (valid : r.Valid) (fits : off+data.size ≤ r.bytes)
    (bytes : BytesAt a r.base off data) : BytesAt b r.base off data := by
  intro k
  rw [← eq _ (regionByte r valid _ (by have := k.isLt; omega))]
  exact bytes k

theorem Sized.transport {r : Region} {a b : Memory} (old : Sized a r) (eq : RegionAgrees r a b) :
    Sized b r := ⟨old.1,old.2.1,old.2.2.1,word_transport eq old.1 old.2.2.1 old.2.2.2⟩

theorem Part.transport {r : Region} {a b : Memory} {off count stride : Nat}
    (old : Part a r off count stride) (eq : RegionAgrees r a b) : Part b r off count stride := by
  obtain ⟨sized,lower,align,fits,offset,length⟩ := old
  exact ⟨sized.transport eq,lower,align,fits,word_transport eq sized.1 (by omega) offset,
    word_transport eq sized.1 (by omega) length⟩

theorem ByteListAt.transport {r : Region} {a b : Memory} {off : Nat} {data : ByteArray}
    (old : ByteListAt a r off data) (eq : RegionAgrees r a b) : ByteListAt b r off data := by
  exact ⟨old.1.transport eq, bytes_transport eq old.1.1.1 (by simpa using old.1.2.2.2.1) old.2⟩

theorem ItemsAt.transport {r : Region} {a b : Memory} {off : Nat} {rs : Array Record}
    (old : ItemsAt a r off rs) (eq : RegionAgrees r a b) : ItemsAt b r off rs := by
  refine ⟨old.1.transport eq,fun i => ?_⟩
  have room := old.1.2.2.2.1
  have idx := i.isLt
  obtain ⟨kind,offset,len,subtree⟩ := old.2 i
  exact ⟨word_transport eq old.1.1.1 (by omega) kind,word_transport eq old.1.1.1 (by omega) offset,
    word_transport eq old.1.1.1 (by omega) len,word_transport eq old.1.1.1 (by omega) subtree⟩

theorem LengthsAt.transport {r : Region} {a b : Memory} {ns : Array Nat}
    (old : LengthsAt a r ns) (eq : RegionAgrees r a b) : LengthsAt b r ns := by
  refine ⟨old.1.transport eq,old.2.1,fun i => ?_⟩
  have room := old.2.1
  unfold scratchSize at room
  exact word_transport eq old.1.1 (by have := i.isLt; omega) (old.2.2 i)

/-- The serial reference result survives any permitted schedule when the two
final memories agree on writable arguments. The initial validity supplies
the independent extent of the fixed-size scalar output. -/
theorem Call.resultAt_transport {c : Call} {entry a b : Memory} {status : Nat}
    (valid : c.valid entry) (old : c.resultAt a status)
    (eq : ∀ r ∈ c.mutableRegions, RegionAgrees r a b) : c.resultAt b status := by
  cases c with
  | decode encoded items off data =>
    cases result : rlp_decode data items.bytes with
    | error e => simpa only [Call.resultAt,result] using old
    | ok rs =>
      simp only [Call.resultAt,result] at old ⊢
      exact ⟨old.1, old.2.transport (eq items (by simp [Call.mutableRegions]))⟩
  | measure items data scratch io bo rs bytes =>
    cases result : rlp_measure rs bytes scratch.bytes with
    | error e => simpa only [Call.resultAt,result] using old
    | ok ns =>
      simp only [Call.resultAt,result] at old ⊢
      exact ⟨old.1, old.2.transport (eq scratch (by simp [Call.mutableRegions]))⟩
  | encodeSize items data scratch out io bo rs bytes =>
    cases result : rlp_encode_size rs bytes scratch.bytes with
    | error e => simpa only [Call.resultAt,result] using old
    | ok n =>
      simp only [Call.resultAt,result] at old ⊢
      exact ⟨old.1, word_transport (eq out (by simp [Call.mutableRegions])) valid.2.1
        (by rw [valid.2.2.2]; decide) old.2⟩
  | encode items data scratch out io bo rs bytes =>
    cases result : rlp_encode rs bytes scratch.bytes out.bytes with
    | error e => simpa only [Call.resultAt,result] using old
    | ok bytes =>
      simp only [Call.resultAt,result] at old ⊢
      exact ⟨old.1, old.2.transport (eq out (by simp [Call.mutableRegions]))⟩

end Rlp.Layout
