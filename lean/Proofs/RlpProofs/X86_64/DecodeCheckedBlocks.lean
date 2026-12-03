import RlpProofs.X86_64.DecodeCheckEarly
import RlpProofs.X86_64.DecodeCheckShort
import RlpProofs.X86_64.DecodeCheckList
import RlpProofs.X86_64.DecodeCheckLength
import RlpProofs.X86_64.DecodeCheckPayload
import RlpProofs.X86_64.DecodeCheckStores
import RlpProofs.X86_64.DecodeCheckFinish
import RlpProofs.X86_64.DecodeCompareEarly
import RlpProofs.X86_64.DecodeCompareShort
import RlpProofs.X86_64.DecodeCompareList
import RlpProofs.X86_64.DecodeCompareLength
import RlpProofs.X86_64.DecodeComparePayload
import RlpProofs.X86_64.DecodeCompareStores
import RlpProofs.X86_64.DecodeCompareFinish

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart)

theorem decoder_all_blocks (p : DecodePart) (s : Cpu) : DecoderRealizes p s := by
  cases p with
  | tag => exact decoder_tag_block s
  | literalRoot => exact decoder_literal_root_block s
  | literalLength => exact decoder_literal_length_block s
  | literal => exact decoder_literal_block s
  | byteTag => exact decoder_byteTag_block s
  | shortBytes => exact decoder_shortBytes_block s
  | shortBytesRoot => exact decoder_shortBytesRoot_block s
  | shortBytesTrailing => exact decoder_shortBytesTrailing_block s
  | singletonLength => exact decoder_singletonLength_block s
  | singletonByte => exact decoder_singletonByte_block s
  | bytePayload => exact decoder_bytePayload_block s
  | longBytesTag => exact decoder_longBytesTag_block s
  | longBytes => exact decoder_longBytes_block s
  | listTag => exact decoder_listTag_block s
  | shortList => exact decoder_shortList_block s
  | shortListRoot => exact decoder_shortListRoot_block s
  | shortListTrailing => exact decoder_shortListTrailing_block s
  | listPayload => exact decoder_listPayload_block s
  | longList => exact decoder_longList_block s
  | widthGuard => exact decoder_widthGuard_block s
  | leadingLengthByte => exact decoder_leadingLengthByte_block s
  | lengthStart => exact decoder_lengthStart_block s
  | lengthDigit => exact decoder_lengthDigit_block s
  | longRoot => exact decoder_longRoot_block s
  | rootCanonical => exact decoder_rootCanonical_block s
  | payloadExtent => exact decoder_payloadExtent_block s
  | exactExtent => exact decoder_exactExtent_block s
  | longTrailing => exact decoder_longTrailing_block s
  | longCanonical => exact decoder_longCanonical_block s
  | longKind => exact decoder_longKind_block s
  | longBytePayload => exact decoder_longBytePayload_block s
  | bytesCapacity => exact decoder_bytesCapacity_block s
  | byteSlot => exact decoder_byteSlot_block s
  | byteStores => exact decoder_byteStores_block s
  | byteNext => exact decoder_byteNext_block s
  | listCapacity => exact decoder_listCapacity_block s
  | listSlot => exact decoder_listSlot_block s
  | listStores => exact decoder_listStores_block s
  | listNext => exact decoder_listNext_block s
  | clearRoot => exact decoder_clearRoot_block s
  | nextOrClose => exact decoder_nextOrClose_block s
  | parentCheck => exact decoder_parentCheck_block s
  | loadParent => exact decoder_loadParent_block s
  | closeParent => exact decoder_closeParent_block s
  | outerCheck => exact decoder_outerCheck_block s
  | restoreParent => exact decoder_restoreParent_block s
  | publish => exact decoder_publish_block s

theorem decoder_all_transitions (p : DecodePart) : DecodeSimulates p := by
  cases p with
  | tag => exact decoder_sim_tag
  | literalRoot => exact decoder_sim_literalRoot
  | literalLength => exact decoder_sim_literalLength
  | literal => exact decoder_sim_literal
  | byteTag => exact decoder_sim_byteTag
  | shortBytes => exact decoder_sim_shortBytes
  | shortBytesRoot => exact decoder_sim_shortBytesRoot
  | shortBytesTrailing => exact decoder_sim_shortBytesTrailing
  | singletonLength => exact decoder_sim_singletonLength
  | singletonByte => exact decoder_sim_singletonByte
  | bytePayload => exact decoder_sim_bytePayload
  | longBytesTag => exact decoder_sim_longBytesTag
  | longBytes => exact decoder_sim_longBytes
  | listTag => exact decoder_sim_listTag
  | shortList => exact decoder_sim_shortList
  | shortListRoot => exact decoder_sim_shortListRoot
  | shortListTrailing => exact decoder_sim_shortListTrailing
  | listPayload => exact decoder_sim_listPayload
  | longList => exact decoder_sim_longList
  | widthGuard => exact decoder_sim_widthGuard
  | leadingLengthByte => exact decoder_sim_leadingLengthByte
  | lengthStart => exact decoder_sim_lengthStart
  | lengthDigit => exact decoder_sim_lengthDigit
  | longRoot => exact decoder_sim_longRoot
  | rootCanonical => exact decoder_sim_rootCanonical
  | payloadExtent => exact decoder_sim_payloadExtent
  | exactExtent => exact decoder_sim_exactExtent
  | longTrailing => exact decoder_sim_longTrailing
  | longCanonical => exact decoder_sim_longCanonical
  | longKind => exact decoder_sim_longKind
  | longBytePayload => exact decoder_sim_longBytePayload
  | bytesCapacity => exact decoder_sim_bytesCapacity
  | byteSlot => exact decoder_sim_byteSlot
  | byteStores => exact decoder_sim_byteStores
  | byteNext => exact decoder_sim_byteNext
  | listCapacity => exact decoder_sim_listCapacity
  | listSlot => exact decoder_sim_listSlot
  | listStores => exact decoder_sim_listStores
  | listNext => exact decoder_sim_listNext
  | clearRoot => exact decoder_sim_clearRoot
  | nextOrClose => exact decoder_sim_nextOrClose
  | parentCheck => exact decoder_sim_parentCheck
  | loadParent => exact decoder_sim_loadParent
  | closeParent => exact decoder_sim_closeParent
  | outerCheck => exact decoder_sim_outerCheck
  | restoreParent => exact decoder_sim_restoreParent
  | publish => exact decoder_sim_publish

end Rlp.X86_64
