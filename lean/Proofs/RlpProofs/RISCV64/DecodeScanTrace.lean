import RlpProofs.RISCV64.DecodeTableEvents
import RlpProofs.RISCV64.DecodeHeaderRanges
import RlpProofs.RISCV64.DecodeScanPlan

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)
open Rlp.ARM64 (linkedRecord)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def scanTrace (base source dest : Addr) (input : ByteArray) (cap pos stop : Nat) (bound : stop ≤ input.size)
    (fs : List (Frame input.size)) (count : Nat) (atTag : Bool) : List Event :=
  let table := tableTrace base dest
  table 0 (if atTag then [] else [.nextOrClose]) ++
    if here : pos < stop then
      headerTrace base source pos none (decodeHeaderParts input pos stop here bound fs.isEmpty) ++
        (match readHeader input pos stop here bound fs.isEmpty with
        | .error _ => []
        | .ok head =>
          if count < cap then
            table count (decodeRecordParts head.kind true) ++
              (match hk : head.kind with
              | .bytes => scanTrace base source dest input cap (head.start+head.length) stop bound fs (count+1) false
              | .list => scanTrace base source dest input cap head.start (head.start+head.length) (head.inside.trans bound)
                  (⟨count,stop,bound⟩::fs) (count+1) false)
          else table count (decodeRecordParts head.kind false))
    else
      table 0 [.parentCheck] ++
        match fs with
        | [] => table 0 [.publish]
        | f::rest => table f.index [.loadParent,.closeParent,.outerCheck] ++
          (if rest.isEmpty then table 0 [.publish] else
            table (parentLink rest) [.restoreParent] ++ scanTrace base source dest input cap pos f.stop f.bound rest count false)
termination_by (input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp
    | apply Prod.Lex.left; have := head.progress; have := head.inside; omega
    | apply Prod.Lex.left; have := head.listProgress hk; have := head.inside; omega

end Rlp.RISCV64
