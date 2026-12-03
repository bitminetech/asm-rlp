import RlpProofs.RISCV64.DecodeHeadEffects
import RlpProofs.RISCV64.DecodeTableEffects

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)

theorem DecodePart.realizes (part : DecodePart) (s : CPU) : part.Realizes s := by
  cases part with
  | tag => exact DecodePart.tag_effect s
  | literalRoot => exact DecodePart.literalRoot_effect s
  | literalLength => exact DecodePart.literalLength_effect s
  | literal => exact DecodePart.literal_effect s
  | byteTag => exact DecodePart.byteTag_effect s
  | shortBytes => exact DecodePart.shortBytes_effect s
  | shortBytesRoot => exact DecodePart.shortBytesRoot_effect s
  | shortBytesTrailing => exact DecodePart.shortBytesTrailing_effect s
  | singletonLength => exact DecodePart.singletonLength_effect s
  | singletonByte => exact DecodePart.singletonByte_effect s
  | bytePayload => exact DecodePart.bytePayload_effect s
  | longBytesTag => exact DecodePart.longBytesTag_effect s
  | longBytes => exact DecodePart.longBytes_effect s
  | listTag => exact DecodePart.listTag_effect s
  | shortList => exact DecodePart.shortList_effect s
  | shortListRoot => exact DecodePart.shortListRoot_effect s
  | shortListTrailing => exact DecodePart.shortListTrailing_effect s
  | listPayload => exact DecodePart.listPayload_effect s
  | longList => exact DecodePart.longList_effect s
  | widthGuard => exact DecodePart.widthGuard_effect s
  | leadingLengthByte => exact DecodePart.leadingLengthByte_effect s
  | lengthStart => exact DecodePart.lengthStart_effect s
  | lengthDigit => exact DecodePart.lengthDigit_effect s
  | longRoot => exact DecodePart.longRoot_effect s
  | rootCanonical => exact DecodePart.rootCanonical_effect s
  | payloadExtent => exact DecodePart.payloadExtent_effect s
  | exactExtent => exact DecodePart.exactExtent_effect s
  | longTrailing => exact DecodePart.longTrailing_effect s
  | longCanonical => exact DecodePart.longCanonical_effect s
  | longKind => exact DecodePart.longKind_effect s
  | longBytePayload => exact DecodePart.longBytePayload_effect s
  | bytesCapacity => exact DecodePart.bytesCapacity_effect s
  | byteSlot => exact DecodePart.byteSlot_effect s
  | byteStores => exact DecodePart.byteStores_effect s
  | byteNext => exact DecodePart.byteNext_effect s
  | listCapacity => exact DecodePart.listCapacity_effect s
  | listSlot => exact DecodePart.listSlot_effect s
  | listStores => exact DecodePart.listStores_effect s
  | listNext => exact DecodePart.listNext_effect s
  | clearRoot => exact DecodePart.clearRoot_effect s
  | nextOrClose => exact DecodePart.nextOrClose_effect s
  | parentCheck => exact DecodePart.parentCheck_effect s
  | loadParent => exact DecodePart.loadParent_effect s
  | closeParent => exact DecodePart.closeParent_effect s
  | outerCheck => exact DecodePart.outerCheck_effect s
  | restoreParent => exact DecodePart.restoreParent_effect s
  | publish => exact DecodePart.publish_effect s

theorem decode_walk_sites (s : CPU) (path : List DecodePart) :
    blockObservations (decodeRows s path) = decodeSites s path := by
  induction path generalizing s with
  | nil => rfl
  | cons p rest ih =>
    rw [decodeRows,decodeSites]
    change List.map _ (_ ++ _) = _
    rw [List.map_append]
    exact congrArg₂ List.append (p.realizes s).events (ih _)

end Rlp.RISCV64
