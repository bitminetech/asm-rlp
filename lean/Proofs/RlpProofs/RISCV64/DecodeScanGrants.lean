import RlpProofs.RISCV64.DecodeScanTrace
import RlpProofs.RISCV64.DecodeSlotLoans
import RlpProofs.RISCV64.DecodeHeaderGrants

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region)
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Placement)
open Rlp.ARM64 (DecodeSlotsReady)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The table is initialized in preorder. A close/restore read can only use
a previous four-word record store, including in the nested-list error paths. -/
theorem decode_scan_grants {c : Call} {place : Placement} (base source : Addr) (input : ByteArray) (items : Region)
    (loan : DecodeOutputLoan c place items)
    (wire : ∀ i, i < input.size → place.footprint c (source+BitVec.ofNat 64 i) ∧ c.inputReadable (source+BitVec.ofNat 64 i))
    (pos stop : Nat) (bound : stop ≤ input.size) (within : pos ≤ stop) (fs : List (Frame input.size)) (count : Nat) (atTag : Bool)
    (nested : NestedExtents stop fs) (cap : count ≤ recordsThatFit items.bytes) (live : pos = stop → 0 < count)
    (stack : ∀ f ∈ fs, f.index < count) (prior : List Addr) (slots : DecodeSlotsReady items.base count prior) :
    DecodeGrants c place prior (scanTrace base source items.base input (recordsThatFit items.bytes) pos stop bound fs count atTag) := by
  rw [scanTrace.eq_def]
  dsimp only
  apply DecodeGrants.append (decode_test_grants _ _ _ (by cases atTag <;> simp))
  by_cases here : pos < stop
  · rw [dif_pos here]
    apply DecodeGrants.append (decode_header_grants (fun j h => wire j (Nat.lt_of_lt_of_le h bound)) (decode_header_ranges input here bound fs.isEmpty))
    cases parsed : readHeader input pos stop here bound fs.isEmpty with
    | error e => exact .nil _ _ _
    | ok head =>
      dsimp only
      by_cases fit : count < recordsThatFit items.bytes
      · rw [if_pos fit]
        apply DecodeGrants.chain (loan.store base head.kind fit)
        let next := (tableTrace base items.base count (decodeRecordParts head.kind true)).flatMap (·.writes)++prior
        have newSlots : DecodeSlotsReady items.base (count+1) next := decode_slot_grow _ _ head.kind slots
        have older : ∀ f ∈ fs, f.index < count+1 := fun f h => (stack f h).trans_le (Nat.le_succ _)
        cases hk : head.kind with
        | bytes =>
          have progress := head.progress
          have span := head.inside
          simpa only [next,hk] using decode_scan_grants base source input items loan wire (head.start+head.length) stop bound span fs (count+1) false
            nested fit (fun _ => by omega) older next newSlots
        | list =>
          have progress := head.listProgress hk
          have span := head.inside
          have nextStack : ∀ f ∈ (⟨count,stop,bound⟩ :: fs : List (Frame input.size)), f.index < count+1 := by
            intro f seen
            rcases List.mem_cons.mp seen with rfl | later
            · exact Nat.lt_succ_self _
            · exact older f later
          simpa only [next,hk] using decode_scan_grants base source input items loan wire head.start (head.start+head.length) (span.trans bound) (by omega)
            (⟨count,stop,bound⟩::fs) (count+1) false (nested.push parsed) fit (fun _ => by omega) nextStack next newSlots
      · rw [if_neg fit]
        exact decode_refusal_grants _ _ _ _
  · rw [dif_neg here]
    apply DecodeGrants.append (decode_test_grants _ _ _ (.inr (.inr rfl)))
    have same : pos = stop := by omega
    have nonempty := live same
    have room := positive_slots_fit nonempty cap
    cases fs with
    | nil => exact loan.publish base (by omega)
    | cons f rest =>
      apply DecodeGrants.append (loan.close base slots cap (stack f List.mem_cons_self))
      have outer := nested.pop
      cases rest with
      | nil => exact loan.publish base (by omega)
      | cons g gs =>
        apply DecodeGrants.append (loan.restore base slots cap (stack g (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact decode_scan_grants base source input items loan wire pos f.stop f.bound (within.trans outer.1) (g::gs) count false
          outer.2.2 cap (fun _ => nonempty) (fun r seen => stack r (List.mem_cons_of_mem _ seen)) prior slots
termination_by (input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; subst_vars; simp
    | apply Prod.Lex.left; omega

end Rlp.RISCV64
