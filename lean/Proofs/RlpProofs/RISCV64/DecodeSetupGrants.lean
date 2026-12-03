import RlpProofs.RISCV64.DecodeSlotLoans
import RlpProofs.RISCV64.DecodeEntrySites

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr Width)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Event Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem decode_input_header_grant {encoded items : Region} {off n site : Nat} {input : ByteArray}
    {p : Placement} {auth : Authority} {s : State} (base : Addr) (prior : List Addr)
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth s)
    (field : n = 8 ∨ n = 16) :
    EventGrant (.decode encoded items off input) p prior ((readSite site (encoded.base+BitVec.ofNat 64 n)).atBase base) := by
  let c := Call.decode encoded items off input
  have layout : ByteListAt s.cpu.mem.read8 encoded off input := entry.2.1.1
  have valid := layout.1.1.1
  have align := layout.1.1.2.1
  have start := layout.1.2.1
  have fit := layout.1.2.2.2.1
  have enough : 24 ≤ encoded.bytes := by omega
  have header : (Region.mk encoded.base 24).Valid := by
    unfold Region.Valid at valid ⊢
    change encoded.base.toNat+24 ≤ 2^64
    omega
  have admitted (j : Nat) (h : j < 8) :
      let a := (encoded.base+BitVec.ofNat 64 n)+BitVec.ofNat 64 j
      p.footprint c a ∧ c.inputReadable a := by
    dsimp only
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    have within : n+j < 24 := by omega
    exact ⟨⟨encoded,by simp [c,Call.inputs],caller_region_contains_offset _ valid _ (by omega)⟩,
      Or.inl (caller_region_contains_offset _ header _ within)⟩
  have aligned : (encoded.base+BitVec.ofNat 64 n).toNat % 8 = 0 := by
    unfold Region.Valid at valid
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt (by omega : encoded.base.toNat+n < 2^64)]
    omega
  apply EventGrant.read (w:=.double)
  · exact ⟨aligned,fun j h => ⟨(admitted j h).1,Or.inl (admitted j h).2⟩⟩
  · intro a member
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp member
    exact .inl (.inl (admitted j (List.mem_range.mp h)).2)

theorem decode_items_header_grant {encoded items : Region} {off site : Nat} {input : ByteArray}
    {p : Placement} {auth : Authority} {s : State} (base : Addr) (prior : List Addr)
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth s) :
    EventGrant (.decode encoded items off input) p prior ((readSite site items.base).atBase base) := by
  have layout : Sized s.cpu.mem.read8 items := entry.2.1.2
  have valid := layout.1
  have enough := layout.2.2.1
  have header : (Region.mk items.base 8).Valid := by
    unfold Region.Valid at valid ⊢
    change items.base.toNat+8 ≤ 2^64
    omega
  have grant := ((decode_output_loan entry).word 0 (by decide) (by omega)).1
  apply EventGrant.read (w:=.double)
  · simpa using grant
  · intro a member
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp member
    exact .inl (.inr (caller_region_contains_offset _ header _ (List.mem_range.mp h)))

theorem decode_setup_block_grants {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {auth : Authority} {s : State} (b : DecodeSetupBlock) (base : Addr) (prior : List Addr)
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth s) :
    DecodeGrants (.decode encoded items off input) p prior ((b.eventSites encoded.base items.base).map (MeasureEventSite.atBase base)) := by
  apply DecodeGrants.of_events
  intro e hit
  obtain ⟨site,member,rfl⟩ := List.mem_map.mp hit
  cases b <;> simp only [DecodeSetupBlock.eventSites,bareSites,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at member
  case input =>
    rcases member with rfl|rfl|rfl|rfl
    · exact decode_input_header_grant (n:=8) _ _ entry (.inl rfl)
    · exact EventGrant.bare _ _ _ _ _
    · exact decode_input_header_grant (n:=16) _ _ entry (.inr rfl)
    · exact EventGrant.bare _ _ _ _ _
  case capacity =>
    rcases member with rfl|rfl|rfl|rfl|rfl
    · exact EventGrant.bare _ _ _ _ _
    · exact decode_items_header_grant _ _ entry
    all_goals exact EventGrant.bare _ _ _ _ _
  case subtract =>
    rcases member with rfl|rfl <;> exact EventGrant.bare _ _ _ _ _
  case «initialize» =>
    rcases member with rfl|rfl|rfl|rfl <;> exact EventGrant.bare _ _ _ _ _

theorem decode_setup_grants {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {auth : Authority} {s : State}
    (base : Addr) (prior : List Addr) (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth s) :
    DecodeGrants (.decode encoded items off input) p prior (setupTrace base encoded.base items.base items.bytes) := by
  unfold setupTrace
  apply DecodeGrants.append (decode_setup_block_grants .input _ prior entry)
  apply DecodeGrants.append (decode_setup_block_grants .capacity _ prior entry)
  apply DecodeGrants.append _ (decode_setup_block_grants .initialize _ prior entry)
  split
  · exact .nil _ _ _
  · exact decode_setup_block_grants .subtract _ prior entry

end Rlp.RISCV64
