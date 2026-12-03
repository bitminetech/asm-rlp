import RlpProofs.ARM64.DecodeScanState
import RlpProofs.ARM64.DecodePublish

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)

structure DecodeAddresses where
  base : Addr
  sp : Addr
  wire : Addr
  table : Addr

def DecodeWorld.addresses (w : DecodeWorld) : DecodeAddresses := ⟨w.base,w.original.sp,w.source,w.output.base⟩

def checkEvents (a : DecodeAddresses) := decodeStraight (a.base+0x1b8) a.sp 2

def scanApproach (a : DecodeAddresses) (pc : Addr) :=
  if pc = a.base+0x38 then [] else checkEvents a

@[simp] theorem scanApproach_start (a : DecodeAddresses) : scanApproach a (a.base+0x38) = [] := if_pos rfl

@[simp] theorem scanApproach_check (a : DecodeAddresses) : scanApproach a (a.base+0x1b8) = checkEvents a := by
  apply if_neg
  intro eq
  have h := congrArg (fun x : Addr => x-a.base) eq
  simp only [BitVec.add_comm a.base,BitVec.add_sub_cancel] at h
  exact (by decide : (0x1b8 : Addr) ≠ 0x38) h

theorem scanApproach_world_check (w : DecodeWorld) : scanApproach w.addresses (w.base+0x1b8) = checkEvents w.addresses :=
  scanApproach_check w.addresses

def storeEvents (a : DecodeAddresses) (k : Kind) (count : Nat) :=
  emitEvents a.base a.sp a.table k count ++ [measureEvent (a.base+0x1b4) a.sp]

def closeEvents (a : DecodeAddresses) (idx : Nat) :=
  popEvents a.base a.sp a.table idx ++ decodeStraight (a.base+0x1dc) a.sp 2

/-- Linked event sequence after the closing test has selected a new item or
a completed extent. A successful store or parent restore visits the test again. -/
def scanEvents (a : DecodeAddresses) (input : ByteArray) (cap pos stop : Nat) (bound : stop ≤ input.size)
    (fs : List (Frame input.size)) (count : Nat) : List Event :=
  if here : pos < stop then
    let parsed := headerEvents a.base a.sp a.wire input pos stop fs.isEmpty (input[pos]'(by omega)) bound
    parsed ++ (match readHeader input pos stop here bound fs.isEmpty with
      | .error _ => []
      | .ok head =>
        if count ≥ cap then decodeStraight (a.base+BitVec.ofNat 64 (slotGuardAt head.kind)) a.sp 2
        else storeEvents a head.kind count ++ checkEvents a ++
          match hk : head.kind with
          | .bytes => scanEvents a input cap (head.start+head.length) stop bound fs (count+1)
          | .list => scanEvents a input cap head.start (head.start+head.length) (head.inside.trans bound)
              (⟨count,stop,bound⟩::fs) (count+1))
  else decodeStraight (a.base+0x1c0) a.sp 2 ++
    match fs with
    | [] => publishEvents a.base a.sp a.table
    | f::rest =>
      closeEvents a f.index ++
        match rest with
        | [] => publishEvents a.base a.sp a.table
        | g::gs => restoreEvents a.base a.sp a.table g.index ++ checkEvents a ++ scanEvents a input cap pos f.stop f.bound (g::gs) count
termination_by (input.size-pos,fs.length)
decreasing_by
  · apply Prod.Lex.left; have := head.progress; have := head.inside; omega
  · apply Prod.Lex.left; have := head.listProgress hk; have := head.inside; omega
  · apply Prod.Lex.right; simp

end Rlp.ARM64
