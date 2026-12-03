import RlpProofs.RISCV64.DecodeTableGrants
import RlpProofs.RISCV64.DecodeCallerArena

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference
open Rlp.ARM64 (DecodeByte DecodeSlotsReady)

structure DecodeOutputLoan (c : Call) (p : Placement) (items : Region) : Prop where
  word : ∀ off : Nat, off % 8 = 0 → off+8 ≤ items.bytes →
    AccessAuthorized c p (.read (items.base+BitVec.ofNat 64 off) .double) ∧
    AccessAuthorized c p (.write (items.base+BitVec.ofNat 64 off) .double)

theorem decode_output_loan {encoded items : Region} {wireOff : Nat} {bytes : ByteArray} {p : Placement} {auth : Authority} {s : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items wireOff bytes) p auth s) :
    DecodeOutputLoan (.decode encoded items wireOff bytes) p items := by
  have size : Sized s.cpu.mem.read8 items := entry.2.1.2
  refine ⟨?_⟩
  intro off aligned room
  have valid := size.1
  have low := size.2.1
  have addr : (items.base+BitVec.ofNat 64 off).toNat % 8 = 0 := by
    unfold Region.Valid at valid
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off < 2^64),Nat.mod_eq_of_lt (by omega : items.base.toNat+off < 2^64)]
    omega
  have inside (j : Nat) (bound : j < 8) : items.Contains (items.base+BitVec.ofNat 64 off+BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  have shared (j : Nat) (bound : j < 8) :
      ∃ r ∈ (Call.decode encoded items wireOff bytes).mutableRegions, r.Contains (items.base+BitVec.ofNat 64 off+BitVec.ofNat 64 j) :=
    ⟨items,by simp [Call.mutableRegions],inside j bound⟩
  exact ⟨⟨addr,fun j h => ⟨⟨items,by simp [Call.mutableRegions,Call.inputs],inside j h⟩,Or.inr (Or.inr (Or.inr (shared j h)))⟩⟩,
    addr,fun j h => Or.inr (shared j h)⟩

theorem DecodeOutputLoan.slot {c p items} (loan : DecodeOutputLoan c p items) {i f : Nat}
    (index : i < recordsThatFit items.bytes) (small : f ≤ 24) (aligned : f % 8 = 0) :
    AccessAuthorized c p (.read (slotFieldAddr items.base i f) .double) ∧
    AccessAuthorized c p (.write (slotFieldAddr items.base i f) .double) := by
  have room := positive_slots_fit (by omega : 0 < i+1) index
  have grant := loan.word (slotOffset i+f) (by unfold slotOffset; omega) (by unfold slotOffset; omega)
  simpa only [slotFieldAddr,BitVec.ofNat_add,BitVec.add_assoc] using grant

theorem decode_slot_ready {dest : Addr} {prior : List Addr} {count i f : Nat} (cells : DecodeSlotsReady dest count prior)
    (inside : i < count) (small : f ≤ 24) : ∀ a ∈ addressSpan (slotFieldAddr dest i f) 8, a ∈ prior := by
  intro a member
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp member
  have fit := List.mem_range.mp k
  apply cells i inside
  refine ⟨f+j,by omega,?_⟩
  simp [slotFieldAddr,BitVec.ofNat_add,BitVec.add_assoc]

theorem decode_slot_grow (base dest : Addr) {prior : List Addr} {i : Nat} (k : Kind) (cells : DecodeSlotsReady dest i prior) :
    DecodeSlotsReady dest (i+1) ((tableTrace base dest i (decodeRecordParts k true)).flatMap (·.writes)++prior) := by
  intro j small a byte
  rw [decode_emit_initializes,List.mem_append]
  by_cases same : j = i
  · subst j
    obtain ⟨lane,lt,eq⟩ := byte
    let f := lane / 8 * 8
    have field : f ∈ ([0,8,16,24] : List Nat) := by simp [f]; omega
    apply Or.inl
    apply List.mem_flatMap.mpr
    refine ⟨f,field,List.mem_map.mpr ⟨lane%8,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩⟩
    change slotFieldAddr dest i f+BitVec.ofNat 64 (lane%8) = a
    rw [eq]
    have offset : f+lane%8 = lane := by dsimp [f]; omega
    simp only [slotFieldAddr,BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_assoc,offset]
  · exact .inr (cells j (by omega) _ byte)

theorem DecodeOutputLoan.store {c p items prior} (loan : DecodeOutputLoan c p items) (base : Addr) (k : Kind)
    {i : Nat} (fit : i < recordsThatFit items.bytes) :
    DecodeGrants c p prior (tableTrace base items.base i (decodeRecordParts k true)) := by
  apply decode_emit_grants
  intro f member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> exact (loan.slot fit (by decide) (by decide)).2

theorem DecodeOutputLoan.close {c p items prior count} (loan : DecodeOutputLoan c p items) (base : Addr)
    (slots : DecodeSlotsReady items.base count prior) (cap : count ≤ recordsThatFit items.bytes) {i : Nat} (fit : i < count) :
    DecodeGrants c p prior (tableTrace base items.base i [.loadParent,.closeParent,.outerCheck]) := by
  have auth := loan.slot (f:=24) (lt_of_lt_of_le fit cap) (by decide) (by decide)
  apply grants_of_operands (decode_close_operands _ _ _)
  intro e mem
  rcases List.mem_cons.mp mem with read | more
  · exact decode_grant_read_pair read auth.1 (decode_slot_ready slots fit (by decide))
  · exact decode_grant_write_pair (List.mem_singleton.mp more) auth.2

theorem DecodeOutputLoan.restore {c p items prior count} (loan : DecodeOutputLoan c p items) (base : Addr)
    (slots : DecodeSlotsReady items.base count prior) (cap : count ≤ recordsThatFit items.bytes) {i : Nat} (fit : i < count) :
    DecodeGrants c p prior (tableTrace base items.base i [.restoreParent]) := by
  have inside := lt_of_lt_of_le fit cap
  apply grants_of_operands (decode_restore_operands _ _ _)
  intro e mem
  rcases List.mem_cons.mp mem with a | b
  · exact decode_grant_read_pair a (loan.slot (f:=8) inside (by decide) (by decide)).1 (decode_slot_ready slots fit (by decide))
  · exact decode_grant_read_pair (List.mem_singleton.mp b) (loan.slot (f:=16) inside (by decide) (by decide)).1 (decode_slot_ready slots fit (by decide))

theorem DecodeOutputLoan.publish {c p items prior} (loan : DecodeOutputLoan c p items) (base : Addr) (room : 24 ≤ items.bytes) :
    DecodeGrants c p prior (tableTrace base items.base 0 [.publish]) := by
  apply grants_of_operands (decode_publish_operands _ _)
  intro e member
  rcases List.mem_cons.mp member with a | b
  · exact decode_grant_write_pair a (loan.word 8 (by decide) (by omega)).2
  · exact decode_grant_write_pair (List.mem_singleton.mp b) (loan.word 16 (by decide) (by omega)).2

end Rlp.RISCV64
