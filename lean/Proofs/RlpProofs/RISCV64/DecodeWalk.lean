import RlpProofs.RISCV64.DecodeHeadEffects
import RlpProofs.RISCV64.DecodeTableEffects

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)

def DecodePart.after (part : DecodePart) (s : CPU) := applySites s part.rows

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
theorem DecodePart.after_pc (p : DecodePart) (s : CPU) : (p.after s).pc = (p.summary s).next := (p.realizes s).next
theorem DecodePart.after_reg (p : DecodePart) (s : CPU) (r : Reg) :
    (p.after s).reg r = decodeRegister s r (p.summary s).changed := (p.realizes s).registers r
theorem DecodePart.after_mem (p : DecodePart) (s : CPU) : (p.after s).mem = (p.summary s).memory := (p.realizes s).memory

def decodeWalk (s : CPU) : List DecodePart → CPU
  | [] => s
  | p::rest => decodeWalk (p.after s) rest

def decodeRows (s : CPU) : List DecodePart → List (CPU × Op)
  | [] => []
  | p::rest => positionRows s p.rows ++ decodeRows (p.after s) rest

def decodeSites (s : CPU) : List DecodePart → List Rlp.Baseline.Event
  | [] => []
  | p::rest => (p.summary s).sites.map (MeasureEventSite.atBase s.pc) ++ decodeSites (p.after s) rest

def DecodeWalkReady (base : Addr) (s : CPU) : List DecodePart → Prop
  | [] => True
  | p::rest => s.pc = Routine.decode.address base+BitVec.ofNat 64 p.offset ∧ DecodeWalkReady base (p.after s) rest

theorem decode_walk_control {base s path} (ready : DecodeWalkReady base s path) :
    ControlPath .decode base s (decodeRows s path) (decodeWalk s path) := by
  induction path generalizing s with
  | nil => exact .nil _
  | cons p rest ih => exact (p.control s ready.1).append (ih ready.2)

theorem decode_walk_sites (s : CPU) (path : List DecodePart) :
    blockObservations (decodeRows s path) = decodeSites s path := by
  induction path generalizing s with
  | nil => rfl
  | cons p rest ih =>
    rw [decodeRows,decodeSites]
    change List.map _ (_ ++ _) = _
    rw [List.map_append]
    exact congrArg₂ List.append (p.realizes s).events (ih _)

theorem decode_walk_append (s : CPU) (left right : List DecodePart) :
    decodeWalk s (left++right) = decodeWalk (decodeWalk s left) right := by
  induction left generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (p.after s)

theorem DecodeWalkReady.append {base s left right} (a : DecodeWalkReady base s left)
    (b : DecodeWalkReady base (decodeWalk s left) right) : DecodeWalkReady base s (left++right) := by
  induction left generalizing s with
  | nil => exact b
  | cons p ps ih => exact ⟨a.1,ih a.2 b⟩

end Rlp.RISCV64
