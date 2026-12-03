import RlpProofs.RISCV64.DecodeCost
import RlpProofs.RISCV64.DecodeRecordWrite
import RlpProofs.DecoderOuter

namespace Rlp.RISCV64
open Rlp.Reference

/-- Enter at the tag for the first item. Each later item first compares its
cursor against the enclosing list end. A root list publishes immediately
after its final backlink is patched. -/
def decodeScanParts (input : ByteArray) (cap pos stop : Nat) (bound : stop ≤ input.size)
    (fs : List (Frame input.size)) (count : Nat) (atTag : Bool) : List DecodePart :=
  let check := if atTag then [] else [DecodePart.nextOrClose]
  if here : pos < stop then
    check ++ decodeHeaderParts input pos stop here bound fs.isEmpty ++
      (match readHeader input pos stop here bound fs.isEmpty with
      | .error _ => []
      | .ok head =>
        if count < cap then
          decodeRecordParts head.kind true ++
            (match hk : head.kind with
            | .bytes => decodeScanParts input cap (head.start+head.length) stop bound fs (count+1) false
            | .list => decodeScanParts input cap head.start (head.start+head.length) (head.inside.trans bound)
                (⟨count,stop,bound⟩ :: fs) (count+1) false)
        else decodeRecordParts head.kind false)
  else
    check ++ [.parentCheck] ++
      match fs with
      | [] => [.publish]
      | f::rest => [.loadParent,.closeParent,.outerCheck] ++
        (if rest.isEmpty then [.publish] else [.restoreParent] ++ decodeScanParts input cap pos f.stop f.bound rest count false)
termination_by (input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp
    | apply Prod.Lex.left; have := head.progress; have := head.inside; omega
    | apply Prod.Lex.left; have := head.listProgress hk; have := head.inside; omega

def decodeScanBudget (size pos depth : Nat) := 256*(1+(size-pos))+32*depth

theorem decode_scan_cost (input : ByteArray) (cap pos stop : Nat) (bound : stop ≤ input.size)
    (fs : List (Frame input.size)) (count : Nat) (atTag : Bool) :
    decodeCost (decodeScanParts input cap pos stop bound fs count atTag) ≤ decodeScanBudget input.size pos fs.length := by
  have checkCost : decodeCost (if atTag then [] else [DecodePart.nextOrClose]) ≤ 1 := by cases atTag <;> decide
  have records (k : Kind) (fit : Bool) : decodeCost (decodeRecordParts k fit) ≤ 20 := by cases k <;> cases fit <;> decide
  rw [decodeScanParts.eq_def]
  dsimp only
  split
  next here =>
    have headCost := decode_header_cost input pos stop here bound fs.isEmpty
    simp only [decodeCost_append]
    cases parsed : readHeader input pos stop here bound fs.isEmpty with
    | error err => simp only [decodeCost,Nat.add_zero]; unfold decodeScanBudget; omega
    | ok head =>
      dsimp only
      by_cases fit : count < cap
      · rw [if_pos fit,decodeCost_append]
        cases hk : head.kind with
        | bytes =>
          have emit := records .bytes true
          dsimp only
          have tail := decode_scan_cost input cap (head.start+head.length) stop bound fs (count+1) false
          have := head.progress; have := head.inside
          unfold decodeScanBudget at *; omega
        | list =>
          have emit := records .list true
          dsimp only
          have tail := decode_scan_cost input cap head.start (head.start+head.length) (head.inside.trans bound)
            (⟨count,stop,bound⟩::fs) (count+1) false
          have := head.listProgress hk; have := head.inside
          unfold decodeScanBudget at *; simp only [List.length_cons] at tail; omega
      · rw [if_neg fit]
        have emit := records head.kind false
        unfold decodeScanBudget; omega
  next done =>
    rw [decodeCost_append,decodeCost_append]
    have parent : decodeCost [.parentCheck] = 2 := rfl
    have publish : decodeCost [.publish] = 3 := rfl
    have close : decodeCost [.loadParent,.closeParent,.outerCheck] = 8 := rfl
    have restore : decodeCost [.restoreParent] = 6 := rfl
    cases fs with
    | nil => rw [parent,publish]; unfold decodeScanBudget; simp; omega
    | cons f rest =>
      simp only [decodeCost_append,parent,close]
      by_cases outer : rest.isEmpty = true
      · rw [if_pos outer,publish]; unfold decodeScanBudget; omega
      · rw [if_neg outer,decodeCost_append,restore]
        have tail := decode_scan_cost input cap pos f.stop f.bound rest count false
        unfold decodeScanBudget at *; simp only [List.length_cons]; omega
termination_by (input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp
    | apply Prod.Lex.left; have := head.progress; have := head.inside; omega
    | apply Prod.Lex.left; have := head.listProgress hk; have := head.inside; omega

end Rlp.RISCV64
