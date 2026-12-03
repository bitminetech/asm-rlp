import RlpProofs.RISCV64.DecodeParts
import RlpReference.Decode

namespace Rlp.RISCV64
open Rlp.Reference EthLib.Serialization.Rlp

def decodeLiteralParts (pos stop : Nat) (root : Bool) : List DecodePart :=
  [.literalRoot] ++ (if root then [.literalLength] else []) ++
    (if root && pos+1 != stop then [] else [.literal])

def decodeShortParts (input : ByteArray) (pos stop n : Nat) (root : Bool) (k : Kind) : List DecodePart :=
  let guard := (if k = .bytes then DecodePart.shortBytes else .shortList)
  let top := (if k = .bytes then DecodePart.shortBytesRoot else .shortListRoot)
  let trailing := (if k = .bytes then DecodePart.shortBytesTrailing else .shortListTrailing)
  if stop-pos ≤ n then [guard] else [guard,top] ++ (if root then [trailing] else []) ++
    (if root && n+1 < stop-pos then [] else
      match k with
      | .list => [.listPayload]
      | .bytes => [.singletonLength] ++ (if n = 1 then [.singletonByte] else []) ++
          (if n = 1 ∧ input[pos+1]! < 0x80 then [] else [.bytePayload]))

def decodeLongEndParts (root : Bool) (k : Kind) (n space : Nat) : List DecodePart :=
  [.longRoot] ++ (if root then [.rootCanonical] else []) ++
    (if root && n < 56 then [] else [.payloadExtent] ++ (if space < n then [] else
      [.exactExtent] ++ (if n = space then [] else [.longTrailing]) ++
        (if root && n != space then [] else [.longCanonical] ++
          (if n < 56 then [] else [.longKind] ++ (if k = .bytes then [.longBytePayload] else [])))))

def decodeLongParts (input : ByteArray) (pos stop width : Nat) (root : Bool) (k : Kind)
    (bound : stop ≤ input.size) : List DecodePart :=
  let entry := if k = .bytes then DecodePart.longBytes else .longList
  [entry,.widthGuard] ++ (if fit : pos+1+width ≤ stop then [.leadingLengthByte] ++
    (if input[pos+1]! = 0 then [] else [.lengthStart] ++ List.replicate width .lengthDigit ++
      decodeLongEndParts root k (readBigEndian input (pos+1) width 0 (by omega)) (stop-(pos+1+width)))
    else [])

def decodeHeaderParts (input : ByteArray) (pos stop : Nat) (here : pos < stop)
    (bound : stop ≤ input.size) (root : Bool) : List DecodePart :=
  let tag := input[pos]'(by omega)
  [.tag] ++ (if tag < 0x80 then decodeLiteralParts pos stop root else [.byteTag] ++
    (if tag.toNat ≤ 0xb7 then decodeShortParts input pos stop (tag.toNat-128) root .bytes else [.longBytesTag] ++
      (if tag.toNat ≤ 0xbf then decodeLongParts input pos stop (tag.toNat-183) root .bytes bound else [.listTag] ++
        (if tag.toNat ≤ 0xf7 then decodeShortParts input pos stop (tag.toNat-192) root .list else
          decodeLongParts input pos stop (tag.toNat-247) root .list bound))))

end Rlp.RISCV64
