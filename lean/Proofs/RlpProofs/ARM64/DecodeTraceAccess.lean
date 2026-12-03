import RlpProofs.ARM64.DecodeOutputExtent
import RlpProofs.ARM64.DecodeScanAccess
import RlpProofs.ARM64.DecodeScheduled

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Event Placement)

private theorem start_block {base sp encoded : Addr} {read write : Addr → Prop}
    (allowed : ∀ x, DecodeByte encoded 8 16 x → read x) :
    DecodeBlock base sp read write (startEvents base sp encoded) := by
  unfold startEvents
  apply DecodeBlock.cons
  · apply DecodeBlock.load (by simp)
    intro x member
    obtain ⟨j,fit,eq⟩ := (decode_range_iff (off := 8)).mp member
    exact allowed x ⟨j,by omega,eq⟩
  · apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
    apply DecodeBlock.cons
    · apply DecodeBlock.load (by simp)
      intro x member
      obtain ⟨j,fit,eq⟩ := (decode_range_iff (off := 16)).mp member
      exact allowed x ⟨8+j,by omega,by rw [show 8+(8+j) = 16+j by omega]; exact eq⟩
    · apply DecodeBlock.scalar; simp

private theorem entry_block {base sp encoded items : Addr} {read write : Addr → Prop}
    (encodedHeader : ∀ x, DecodeByte encoded 8 16 x → read x)
    (itemsHeader : ∀ x, DecodeByte items 0 8 x → read x) :
    DecodeBlock base sp read write (entryEvents base sp encoded items) := by
  unfold entryEvents
  apply DecodeBlock.append
  · apply DecodeBlock.append (start_block encodedHeader)
    apply DecodeBlock.cons (DecodeBlock.scalar (by simp))
    apply DecodeBlock.load (by simp)
    intro x mem
    exact itemsHeader x (decode_range_iff.mp (by simpa using mem))
  · apply DecodeBlock.straight; simp

def decodeRead (call : Call) (addr : Addr) : Prop := call.inputReadable addr ∨ call.headerReadable addr

def decodeWrite (items : Region) (bytes : ByteArray) (addr : Addr) : Prop :=
  items.Contains addr ∧ (decodeOutputRegion items (rlp_decode bytes items.bytes)).Contains addr

/-- The publicly determined trace of an admitted decode reads only initialized
input or earlier output stores and writes exactly within the disclosed region. -/
theorem decoder_access {encoded items : Region} {off : Nat} {bytes : ByteArray} {p : Placement}
    {authority : Authority} {s : Arm64.State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off bytes) p authority s) :
    let a : DecodeAddresses := ⟨p.code.base,s.sp,encoded.base+BitVec.ofNat 64 off,items.base⟩
    DecodeAccess a (decodeRead (.decode encoded items off bytes)) (decodeWrite items bytes) []
      (decoderEvents p.code.base s.sp encoded items off bytes) := by
  let a : DecodeAddresses := ⟨p.code.base,s.sp,encoded.base+BitVec.ofNat 64 off,items.base⟩
  let read := decodeRead (.decode encoded items off bytes)
  let write := decodeWrite items bytes
  obtain ⟨sized,lower,_,fits,_,_⟩ := entry.2.1.1.1
  have encodedBound : 24 ≤ encoded.bytes := by omega
  have header : (Region.mk encoded.base 24).Valid := by
    have valid := sized.1
    unfold Region.Valid at valid ⊢
    change encoded.base.toNat+24 ≤ 2^64
    omega
  have itemsHeader : (Region.mk items.base 8).Valid := by
    have valid := entry.2.1.2.1
    have enough : 8 ≤ items.bytes := entry.2.1.2.2.2.1
    unfold Region.Valid at valid ⊢
    change items.base.toNat+8 ≤ 2^64
    omega
  have inputRead : ∀ x, DecodeByte encoded.base 8 16 x → read x := by
    rintro x ⟨j,h,rfl⟩
    exact .inl (.inl (caller_region_contains_offset _ header _ (by change 8+j < 24; omega)))
  have outputRead : ∀ x, DecodeByte items.base 0 8 x → read x := by
    rintro x ⟨j,h,rfl⟩
    exact .inr (caller_region_contains_offset _ itemsHeader _ (by change 0+j < 8; omega))
  by_cases empty : bytes.size = 0
  · simp only [decoderEvents,if_pos empty]
    exact (start_block inputRead).certify.append (DecodeBlock.straight _ (by simp [a])).certify
  · simp only [decoderEvents,if_neg empty]
    apply DecodeAccess.append
    · apply DecodeAccess.append (entry_block inputRead outputRead).certify
      apply scan_access a bytes (recordsThatFit items.bytes) 0 bytes.size (by rfl) (Nat.zero_le _) [] 0
        trivial (by simp) read write [] (fun j h => .inl (((decode_wire_of_entry entry).2 j h).2.2))
        (by intro i hi; omega)
      have extent := (scan_write_extent bytes (recordsThatFit items.bytes) 0 bytes.size (by rfl) [] #[]
        (Nat.zero_le _) (by simp)).2
      intro op h x hit
      apply decode_write_permitted entry.2.1.2.1 _ hit
      simpa only [rlp_decode,if_neg empty] using extent op h
    · apply DecodeBlock.certify
      apply DecodeBlock.straight
      have fits := resultOffset_fits (rlp_decode bytes items.bytes)
      change ((p.code.base+BitVec.ofNat 64 (resultOffset _))-p.code.base).toNat+4*2 ≤ 0x234
      rw [decode_offset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact fits

end Rlp.ARM64
