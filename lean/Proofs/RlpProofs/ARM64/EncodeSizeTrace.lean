import RlpProofs.ARM64.EncodeSizeResult
import RlpProofs.ARM64.MeasurePublicTrace

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference
open Crypto.Baseline (Region)
open Rlp.Baseline (Event)

def encodeSizeEvents (base sp frame : Addr) (items data scratch output : Region)
    (itemsOffset dataOffset : Nat) (records : Array Record) (bytes : ByteArray) : List Event :=
  ((encodeSizeEntryEvents base sp frame ++
      measureCallEvents base frame items data scratch itemsOffset dataOffset records bytes) ++
    encodeSizeResultEvents base frame scratch output.base records bytes) ++ encodeSizeExitEvents base sp frame

theorem encode_size_events_public (base sp frame : Addr) (items data scratch output : Region)
    (itemsOffset dataOffset : Nat) {records : Array Record} {left right : ByteArray}
    (shape : SameEncodingShape records left right) :
    encodeSizeEvents base sp frame items data scratch output itemsOffset dataOffset records left =
      encodeSizeEvents base sp frame items data scratch output itemsOffset dataOffset records right := by
  have root : subtreeLength records left 0 = subtreeLength records right 0 := by
    simp only [subtreeLength, public_lengths shape]
  unfold encodeSizeEvents encodeSizeResultEvents
  rw [measure_call_events_public base frame items data scratch itemsOffset dataOffset shape, root]

end Rlp.ARM64
