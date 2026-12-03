import Proofs.Baseline
import RlpReference.Encode
import RlpReference.Decode

namespace Rlp.Layout
open Rlp.Reference Crypto.Baseline

/-- Every field in the portable ABI is a little-endian u64.
The extent is granted separately by the caller. -/
def WordAt (m : Memory) (base : Address) (offset value : Nat) : Prop :=
  value < wordLimit ∧ ∀ k : Fin 8,
    m (base + BitVec.ofNat 64 (offset + k.val)) = BitVec.ofNat 8 (value / 256^k.val)

def BytesAt (m : Memory) (base : Address) (offset : Nat) (data : ByteArray) : Prop :=
  ∀ i : Fin data.size, m (base + BitVec.ofNat 64 (offset + i.val)) = data[i.val].toBitVec

def RecordAt (m : Memory) (base : Address) (offset : Nat) (r : Record) : Prop :=
  WordAt m base offset (if r.kind = .bytes then 1 else 2) ∧
  WordAt m base (offset+8) r.offset ∧ WordAt m base (offset+16) r.length ∧
  WordAt m base (offset+24) r.items

def Sized (m : Memory) (region : Region) : Prop :=
  region.Valid ∧ region.base.toNat % 8 = 0 ∧ 8 ≤ region.bytes ∧
  WordAt m region.base 0 region.bytes

def Part (m : Memory) (region : Region) (offset count stride : Nat) : Prop :=
  Sized m region ∧ 24 ≤ offset ∧ offset % 8 = 0 ∧ offset + stride * count ≤ region.bytes ∧
  WordAt m region.base 8 offset ∧ WordAt m region.base 16 count

def ByteListAt (m : Memory) (region : Region) (offset : Nat) (data : ByteArray) : Prop :=
  Part m region offset data.size 1 ∧ BytesAt m region.base offset data

def ItemsAt (m : Memory) (region : Region) (offset : Nat) (records : Array Record) : Prop :=
  Part m region offset records.size 32 ∧
  ∀ i : Fin records.size, RecordAt m region.base (offset + 32*i.val) records[i.val]

def LengthsAt (m : Memory) (scratch : Region) (lengths : Array Nat) : Prop :=
  Sized m scratch ∧ scratchSize lengths.size ≤ scratch.bytes ∧
  ∀ i : Fin lengths.size, WordAt m scratch.base (8 + 8*i.val) lengths[i.val]

/-- The stack and code grants, fixed output and all mutable arguments must be
disjoint from other borrowed regions; two immutable input ranges may overlap. -/
def Separated (readOnly writable : List Region) : Prop :=
  writable.Pairwise Region.Disjoint ∧
  ∀ w ∈ writable, ∀ r ∈ readOnly, w.Disjoint r

inductive Call where
  | decode (encoded items : Region) (offset : Nat) (bytes : ByteArray)
  | measure (items data scratch : Region) (itemsOffset dataOffset : Nat)
      (records : Array Record) (bytes : ByteArray)
  | encodeSize (items data scratch size : Region) (itemsOffset dataOffset : Nat)
      (records : Array Record) (bytes : ByteArray)
  | encode (items data scratch encoded : Region) (itemsOffset dataOffset : Nat)
      (records : Array Record) (bytes : ByteArray)

def Call.inputs : Call → List Region
  | .decode encoded .. => [encoded]
  | .measure items data .. | .encodeSize items data .. | .encode items data .. => [items, data]

def Call.mutableRegions : Call → List Region
  | .decode _ items .. => [items]
  | .measure _ _ scratch .. => [scratch]
  | .encodeSize _ _ scratch out .. | .encode _ _ scratch out .. => [scratch, out]

def Call.argumentPointers : Call → List Address
  | .decode e i .. => [e.base, i.base]
  | .measure i d s .. => [i.base, d.base, s.base]
  | .encodeSize i d s o .. | .encode i d s o .. => [i.base, d.base, s.base, o.base]

private def EncoderInput (m : Memory) (i d s : Region) (ioff doff : Nat)
    (rs : Array Record) (b : ByteArray) : Prop :=
  ItemsAt m i ioff rs ∧ ByteListAt m d doff b ∧ WellFormed rs b ∧ Sized m s

def Call.valid (c : Call) (m : Memory) : Prop :=
  match c with
  | .decode e i off b => ByteListAt m e off b ∧ Sized m i
  | .measure i d s p q rs b => EncoderInput m i d s p q rs b
  | .encodeSize i d s o p q rs b =>
    EncoderInput m i d s p q rs b ∧ o.Valid ∧ o.base.toNat % 8 = 0 ∧ o.bytes = 8
  | .encode i d s o p q rs b => EncoderInput m i d s p q rs b ∧ Sized m o

private def matchesResult {α} (result : Result α) (status : Nat) (success : α → Prop) : Prop :=
  match result with
  | .ok value => status = 0 ∧ success value
  | .error e => status = e.code

/-- Every output byte used to represent the result comes from the final machine
memory. Unused output room and scratch bytes on failure have no prescribed value. -/
def Call.resultAt (c : Call) (m : Memory) (status : Nat) : Prop :=
  match c with
  | .decode _ i _ b => matchesResult (rlp_decode b i.bytes) status (ItemsAt m i 24)
  | .measure _ _ s _ _ rs b => matchesResult (rlp_measure rs b s.bytes) status (LengthsAt m s)
  | .encodeSize _ _ s o _ _ rs b =>
      matchesResult (rlp_encode_size rs b s.bytes) status (WordAt m o.base 0)
  | .encode _ _ s o _ _ rs b =>
      matchesResult (rlp_encode rs b s.bytes o.bytes) status (ByteListAt m o 24)

def Call.instructionBound : Call → Nat
  | .decode _ _ _ b => 2048 * (1 + b.size)
  | .measure _ _ _ _ _ rs _ | .encodeSize _ _ _ _ _ _ rs _ => 2048 * (1 + rs.size)
  | .encode _ _ _ _ _ _ rs _ =>
    2048 * (1 + rs.size + rs.foldl (fun n r => if r.kind = .bytes then n + r.length else n) 0)

end Rlp.Layout

namespace Rlp.Layout
open Crypto.Baseline Rlp.Reference

/-- Public arguments determine control flow and the address trace. For encoding,
only the range of a single-byte leaf (below 0x80 or at least 0x80) is public.
Unsampled bytes in the shared input remain arbitrary. -/
def SameEncodingShape (rs : Array Record) (a b : ByteArray) : Prop :=
  a.size = b.size ∧ ∀ r ∈ rs, r.kind = .bytes → r.length = 1 →
    (a[r.offset]! < 0x80 ↔ b[r.offset]! < 0x80)

def Call.samePublic (a b : Call) : Prop :=
  match a, b with
  | .decode e i p x, .decode e' i' p' y => e = e' ∧ i = i' ∧ p = p' ∧ x = y
  | .measure i d s p q rs x, .measure i' d' s' p' q' rs' y =>
    (i,d,s,p,q,rs) = (i',d',s',p',q',rs') ∧ SameEncodingShape rs x y
  | .encodeSize i d s o p q rs x, .encodeSize i' d' s' o' p' q' rs' y
  | .encode i d s o p q rs x, .encode i' d' s' o' p' q' rs' y =>
    (i,d,s,o,p,q,rs) = (i',d',s',o',p',q',rs') ∧ SameEncodingShape rs x y
  | _, _ => False

def Call.inputReadable (c : Call) (a : Address) : Prop :=
  let inPart := fun (r : Region) (off count stride : Nat) =>
    (Region.mk r.base 24).Contains a ∨ (Region.mk (r.base + BitVec.ofNat 64 off) (stride*count)).Contains a
  match c with
  | .decode e _ p bytes => inPart e p bytes.size 1
  | .measure i d _ p q rs bytes | .encode i d _ _ p q rs bytes | .encodeSize i d _ _ p q rs bytes =>
    inPart i p rs.size 32 ∨ inPart d q bytes.size 1

/-- The fixed u64 returned by encode_size supplies no entry-time input. -/
def Call.headerReadable (c : Call) (a : Address) : Prop :=
  let header := fun (r : Region) => (Region.mk r.base 8).Contains a
  match c with
  | .decode _ i .. => header i
  | .encode _ _ s o .. => header s ∨ header o
  | .measure _ _ s .. | .encodeSize _ _ s .. => header s

/-- Only the canonical payload of a successful encode may carry secret data
into writable argument memory. Size headers, scratch and unused room are public
or remain as supplied by the caller. -/
def Call.permitsSecretOutput (c : Call) (address : Address) : Prop :=
  match c with
  | .encode _ _ s out _ _ records bytes =>
    ∃ encoded, rlp_encode records bytes s.bytes out.bytes = .ok encoded ∧
      (Region.mk (out.base + 24) encoded.size).Contains address
  | _ => False

end Rlp.Layout
