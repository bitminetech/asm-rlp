import RlpProofs.ARM64.EncodeSafe

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference EthLib.Base.ByteOrder Crypto.ARM64.Imported
open Rlp.Baseline (Event)
open Crypto.Baseline (Region)

private def EncodeSite (base : Addr) (event : Event) : Prop :=
  ∃ offset : Nat, 0x390 ≤ offset ∧ offset < 0x528 ∧ event.pc = base+BitVec.ofNat 64 offset

private def EncodeProfile (base sp : Addr) (trace : List Event) : Prop :=
  ∀ e ∈ trace, e.sp = sp ∧ EncodeSite base e

private theorem EncodeProfile.append {base sp : Addr} {left right : List Event}
    (a : EncodeProfile base sp left) (b : EncodeProfile base sp right) :
    EncodeProfile base sp (left++right) :=
  fun e hm => (List.mem_append.mp hm).elim (a e) (b e)

private theorem emptyProfile (base sp : Addr) : EncodeProfile base sp [] := by simp [EncodeProfile]

private theorem profileEvent {base sp : Addr} {event : Event} (offset : Nat)
    (lo : 0x390 ≤ offset) (hi : offset < 0x528)
    (stack : event.sp = sp) (site : event.pc = base+BitVec.ofNat 64 offset) :
    event.sp = sp ∧ EncodeSite base event := ⟨stack,offset,lo,hi,site⟩

private theorem bodyRootProfile (base sp scratch : Addr) :
    EncodeProfile base sp (encodeRootEvents base sp scratch) := by
  intro e member
  simp only [encodeRootEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact profileEvent 0x3b8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3bc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3c0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem capacityProfile (base sp out : Addr) :
    EncodeProfile base sp (encodeCapacityEvents base sp out) := by
  intro e member
  simp only [encodeCapacityEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact profileEvent 0x3c4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3c8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3cc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem headerProfile (base sp out : Addr) :
    EncodeProfile base sp (encodeHeaderEvents base sp out) := by
  intro e member
  simp only [encodeHeaderEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact profileEvent 0x3d0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3d4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem setupProfile (base sp items data : Addr) :
    EncodeProfile base sp (encodeSetupEvents base sp items data) := by
  intro e member
  simp only [encodeSetupEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact profileEvent 0x3d8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3dc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3e0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3e4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3e8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3ec (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3f0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3f4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem selectProfile (base sp descriptor : Addr) :
    EncodeProfile base sp (encodeSelectEvents base sp descriptor) := by
  intro e member
  simp only [encodeSelectEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact profileEvent 0x3f8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3fc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x400 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x404 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem sizeCalculationProfile (base sp length : Addr) :
    EncodeProfile base sp (encodeByteWidthEvents base sp length) := by
  intro e member
  simp only [encodeByteWidthEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact profileEvent 0x448 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x44c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x450 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x454 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem shortHeaderProfile (base sp out : Addr) :
    EncodeProfile base sp (encodeShortBytesHeaderEvents base sp out) := by
  intro e member
  simp only [encodeShortBytesHeaderEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact profileEvent 0x43c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x440 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x444 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem shortListProfile (base sp out : Addr) :
    EncodeProfile base sp (encodeShortListEvents base sp out) := by
  intro e member
  simp only [encodeShortListEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact profileEvent 0x4ac (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x4b0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x4b4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem listCandidateProfile (base sp : Addr) :
    EncodeProfile base sp (encodeListCandidateEvents base sp) := by
  intro e member
  simp only [encodeListCandidateEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact profileEvent 0x4bc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x4c0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x4c4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x4c8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem listFitProfile (base sp cand : Addr) (width : Nat) :
    EncodeProfile base sp (encodeListFitEvents base sp cand width) := by
  intro e member
  simp only [encodeListFitEvents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact profileEvent 0x4cc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x4d0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x4d4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem recordBackedgeProfile (base sp : Addr) :
    EncodeProfile base sp ([measureEvent (base+0x4fc#64) sp, measureEvent (base+0x500#64) sp]) := by
  intro e member
  simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact profileEvent 0x4fc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x500 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem recordGuardProfile (base sp : Addr) :
    EncodeProfile base sp ([measureEvent (base+0x3f8#64) sp, measureEvent (base+0x3fc#64) sp]) := by
  intro e member
  simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact profileEvent 0x3f8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · exact profileEvent 0x3fc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem exitGateProfile (site : EncodeExitGate) (base sp : Addr) :
    EncodeProfile base sp (site.events base sp) := by
  intro e member
  cases site <;>
    simp only [EncodeExitGate.events, EncodeExitGate.offset, List.mem_cons, List.not_mem_nil, or_false] at member
  · rcases member with rfl | rfl
    · exact profileEvent 0x504 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x508 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · rcases member with rfl | rfl
    · exact profileEvent 0x50c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x510 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · subst e
    exact profileEvent 0x514 (by decide) (by decide) rfl rfl

private theorem copyVisitProfile (kind : EncodeCopyWidth) (base sp source out : Addr) :
    EncodeProfile base sp (kind.events base sp source out) := by
  intro e hm
  cases kind <;>
    simp only [EncodeCopyWidth.events, EncodeCopyWidth.offset, List.mem_cons, List.not_mem_nil, or_false] at hm
  · rcases hm with rfl | rfl | rfl | rfl
    · exact profileEvent 0x47c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x480 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x484 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x488 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · rcases hm with rfl | rfl | rfl | rfl
    · exact profileEvent 0x490 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x494 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x498 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x49c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem byteTailProfile (base sp source out : Addr) (n : Nat) :
    EncodeProfile base sp (encodeCopyTailEvents base sp source out n) := by
  have test : EncodeProfile base sp [measureEvent (base+0x48c#64) sp] := by
    intro e hm
    have eq := List.mem_singleton.mp hm
    subst e
    exact profileEvent 0x48c (by decide) (by decide) rfl rfl
  induction n generalizing source out with
  | zero => exact test
  | succ n ih => exact test.append ((copyVisitProfile .byte base sp source out).append (ih _ _))

private theorem copyProfile (base sp source out : Addr) (n : Nat) :
    EncodeProfile base sp (encodeCopyEvents base sp source out n) := by
  rw [encodeCopyEvents]
  have test : EncodeProfile base sp [measureEvent (base+0x474#64) sp, measureEvent (base+0x478#64) sp] := by
    intro e hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact profileEvent 0x474 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x478 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  by_cases tail : n < 8
  · rw [if_pos tail]
    exact test.append (byteTailProfile base sp source out n)
  · rw [if_neg tail]
    exact test.append ((copyVisitProfile .word base sp source out).append
      (copyProfile base sp (source+8#64) (out+8#64) (n-8)))
termination_by n
decreasing_by omega

private theorem digitProfile (site : EncodeLengthSite) (base sp out value : Addr) (n : Nat) :
    EncodeProfile base sp (site.digitEvents base sp out value n) := by
  induction n generalizing out with
  | zero => exact emptyProfile _ _
  | succ n ih =>
    rw [EncodeLengthSite.digitEvents]
    apply EncodeProfile.append _ (ih _)
    intro e hm
    cases site <;>
      simp only [EncodeLengthSite.head, List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with rfl | rfl | rfl | rfl
      · exact profileEvent 0x464 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x468 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x46c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x470 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · rcases hm with rfl | rfl | rfl | rfl
      · exact profileEvent 0x4ec (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x4f0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x4f4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x4f8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem longPrefixProfile (site : EncodeLengthSite) (base sp out : Addr) (payload : Nat) :
    EncodeProfile base sp (site.longPrefixEvents base sp out payload) := by
  unfold EncodeLengthSite.longPrefixEvents
  apply EncodeProfile.append _ (digitProfile _ _ _ _ _ _)
  intro e hm
  cases site <;>
    simp only [EncodeLengthSite.prefixSite, EncodePrefixSite.offset, List.mem_cons, List.not_mem_nil, or_false] at hm
  · rcases hm with rfl | rfl | rfl
    · exact profileEvent 0x458 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x45c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x460 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · rcases hm with rfl | rfl | rfl
    · exact profileEvent 0x4e0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x4e4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x4e8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem listInferenceProfile (base sp : Addr) (payload width : Nat) :
    EncodeProfile base sp (encodeListInferEvents base sp payload width) := by
  rw [encodeListInferEvents]
  apply (listCandidateProfile base sp).append
  by_cases full : width = 8
  · rw [if_pos full]
    exact emptyProfile _ _
  · rw [if_neg full]
    apply (listFitProfile base sp _ _).append
    by_cases more : width < byteLength payload
    · rw [if_pos more]
      apply EncodeProfile.append _ (listInferenceProfile base sp payload (width+1))
      intro e hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact profileEvent 0x4d8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x4dc (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · rw [if_neg more]
      exact emptyProfile _ _
termination_by byteLength payload - width
decreasing_by omega

private theorem selectBytesProfile (base sp source : Addr) (n : Nat) (byte : UInt8) :
    EncodeProfile base sp (encodeByteSelectionEvents base sp source n byte) := by
  unfold encodeByteSelectionEvents
  apply EncodeProfile.append
  · apply EncodeProfile.append
    · intro e hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact profileEvent 0x418 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x41c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · split
      · intro e hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact profileEvent 0x420 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
        · exact profileEvent 0x424 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
        · exact profileEvent 0x428 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact emptyProfile _ _
  · split
    · exact emptyProfile _ _
    · intro e hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact profileEvent 0x434 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x438 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)

private theorem byteRecordProfile (base sp descriptor source out : Addr) (n : Nat) (byte : UInt8) :
    EncodeProfile base sp (encodeByteRecordEvents base sp descriptor source out n byte) := by
  unfold encodeByteRecordEvents encodeBytesAtSelectionEvents
  apply EncodeProfile.append
  · intro e hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact profileEvent 0x408 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x40c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x410 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x414 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · apply (selectBytesProfile base sp source n byte).append
    split
    · intro e hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact profileEvent 0x42c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x430 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact (shortHeaderProfile base sp out).append (copyProfile base sp source (out+1#64) n)
    · exact ((sizeCalculationProfile base sp (BitVec.ofNat 64 n)).append
        (longPrefixProfile .bytes base sp out n)).append (copyProfile base sp source _ n)

private theorem listRecordProfile (base sp slot out : Addr) (n : Nat) :
    EncodeProfile base sp (encodeListRecordEvents base sp slot out n) := by
  unfold encodeListRecordEvents encodeListEmitEvents
  apply EncodeProfile.append
  · intro e hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact profileEvent 0x408 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x40c (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · exact profileEvent 0x4a0 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
  · apply EncodeProfile.append
    · intro e hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact profileEvent 0x4a4 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
      · exact profileEvent 0x4a8 (by decide) (by decide) rfl (by first | rfl | change base + _ + _ = _; rw [BitVec.add_assoc] <;> rfl)
    · split
      · exact shortListProfile _ _ _
      · apply EncodeProfile.append
        · apply EncodeProfile.append _ (listInferenceProfile base sp n 1)
          intro e hm
          have eq := List.mem_singleton.mp hm
          subst e
          exact profileEvent 0x4b8 (by decide) (by decide) rfl rfl
        · exact longPrefixProfile .list _ _ _ _

private theorem recordProfile (base sp : Addr) (items data scratch out : Region)
    (itemsOffset dataOffset : Nat) (records : Array Record) (bytes : ByteArray) (i : Nat) :
    EncodeProfile base sp (encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records bytes i) := by
  unfold encodeRecordEvents encodeRecordBodyEvents
  apply EncodeProfile.append _ (recordBackedgeProfile base sp)
  apply (selectProfile base sp _).append
  dsimp only
  split
  · exact byteRecordProfile _ _ _ _ _ _ _
  · exact listRecordProfile _ _ _ _ _

private theorem recordProfiles (base sp : Addr) (items data scratch out : Region)
    (itemsOffset dataOffset : Nat) (records : Array Record) (bytes : ByteArray) (indices : List Nat) :
    EncodeProfile base sp (indices.flatMap (encodeRecordEvents base sp items data scratch out itemsOffset dataOffset records bytes)) := by
  induction indices with
  | nil => exact emptyProfile _ _
  | cons i t ih => exact (recordProfile base sp items data scratch out itemsOffset dataOffset records bytes i).append ih

private theorem branchProfile (base sp : Addr) :
    EncodeProfile base sp [measureEvent (base+0x3b4#64) sp] := by
  intro e hm
  have eq := List.mem_singleton.mp hm
  subst e
  exact profileEvent 0x3b4 (by decide) (by decide) rfl rfl

private theorem bodyProfile (base sp : Addr) (items data scratch out : Region) (itemsOffset dataOffset : Nat)
    (records : Array Record) (bytes : ByteArray) :
    EncodeProfile base sp (encodeBodyEvents base sp items data scratch out itemsOffset dataOffset records bytes) := by
  unfold encodeBodyEvents
  split
  · unfold encodeSuccessEvents encodeAdmissionEvents encodeForwardEvents
    exact (((((branchProfile base sp).append (bodyRootProfile base sp scratch.base)).append
      (capacityProfile base sp out.base)).append (headerProfile base sp out.base)).append
        (setupProfile base sp items.base data.base)).append
          (((recordProfiles base sp items data scratch out itemsOffset dataOffset records bytes _).append
            (recordGuardProfile base sp)).append (exitGateProfile .success base sp))
  · unfold encodeRefusalEvents
    apply (branchProfile base sp).append
    split
    · exact emptyProfile _ _
    · apply (bodyRootProfile base sp scratch.base).append
      split
      · exact exitGateProfile .overflow _ _
      · exact (capacityProfile base sp out.base).append (exitGateProfile .capacity base sp)

private theorem entrySites (base sp frame : Addr) :
    ∀ e ∈ encodeEntryEvents base sp frame, EncodeSite base e := by
  intro e hm
  simp only [encodeEntryEvents, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x390, by decide, by decide, rfl⟩
  · exact ⟨0x394, by decide, by decide, rfl⟩
  · exact ⟨0x398, by decide, by decide, rfl⟩
  · exact ⟨0x39c, by decide, by decide, rfl⟩
  · exact ⟨0x3a0, by decide, by decide, rfl⟩
  · exact ⟨0x3a4, by decide, by decide, rfl⟩
  · exact ⟨0x3a8, by decide, by decide, rfl⟩
  · exact ⟨0x3ac, by decide, by decide, rfl⟩
  · exact ⟨0x3b0, by decide, by decide, rfl⟩

private theorem exitSites (base frame : Addr) :
    ∀ e ∈ encodeExitEvents base frame, EncodeSite base e := by
  intro e hm
  simp only [encodeExitEvents, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨0x518, by decide, by decide, rfl⟩
  · exact ⟨0x51c, by decide, by decide, rfl⟩
  · exact ⟨0x520, by decide, by decide, rfl⟩
  · exact ⟨0x524, by decide, by decide, rfl⟩

/-- Runtime stack observations stay on the borrowed frame through the
measurement and encoding loops, including the last iteration. -/
theorem encode_stack_trace {stack : Region} {base sp : Addr}
    {items data scratch out : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    (size : stack.bytes = 48) (top : sp = stack.base+48#64)
    (measured : ∀ e ∈ measureCallEvents base stack.base items data scratch itemsOffset dataOffset records bytes,
      e.sp = stack.base) :
    StackTrace stack (encodeEvents base sp stack.base items data scratch out itemsOffset dataOffset records bytes) := by
  unfold encodeEvents
  rw [List.append_assoc (encodeEntryEvents base sp stack.base)]
  apply encode_frame_stack size top
  intro e member
  exact (List.mem_append.mp member).elim (measured e)
    (fun h => (bodyProfile base stack.base items data scratch out itemsOffset dataOffset records bytes e h).1)

/-- Outside the one linked measure call every retired instruction belongs
to the public encode entry's own verified code range. -/
theorem encode_calls {base frame : Addr} {state callee : Arm64.State}
    {items data scratch out : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    (start : state.pc = base+0x390#64) (linked : callee.pc = base+0x240#64)
    (measured : callsAndEffects .measure callee
      (measureCallEvents base frame items data scratch itemsOffset dataOffset records bytes)) :
    callsAndEffects .encode state (encodeEvents base state.sp frame items data scratch out itemsOffset dataOffset records bytes) := by
  intro e member
  have encodeBase : state.pc-BitVec.ofNat 64 0x390 = base := by
    rw [start]
    exact BitVec.add_sub_cancel base 0x390#64
  have measureBase : callee.pc-BitVec.ofNat 64 0x240 = base := by
    rw [linked]
    exact BitVec.add_sub_cancel base 0x240#64
  change (0x390 ≤ (e.pc-(state.pc-BitVec.ofNat 64 0x390)).toNat ∧
    (e.pc-(state.pc-BitVec.ofNat 64 0x390)).toNat < imageBytes) ∨
    ((Rlp.Baseline.Function.encode = .encodeSize ∨ Rlp.Baseline.Function.encode = .encode) ∧
      0x240 ≤ (e.pc-(state.pc-BitVec.ofNat 64 0x390)).toNat ∧
      (e.pc-(state.pc-BitVec.ofNat 64 0x390)).toNat < 0x348)
  rw [encodeBase]
  simp only [encodeEvents, List.mem_append, or_assoc] at member
  have toOffset (inside : EncodeSite base e) :
      0x390 ≤ (e.pc-base).toNat ∧ (e.pc-base).toNat < imageBytes := by
    obtain ⟨i,lo,hi,pc⟩ := inside
    rw [pc, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), imageBytes_eq]
    exact ⟨lo,hi⟩
  rcases member with entry | nested | body | exit
  · exact .inl (toOffset (entrySites base state.sp frame e entry))
  · have h := measured e nested
    change (0x240 ≤ (e.pc-(callee.pc-BitVec.ofNat 64 0x240)).toNat ∧
      (e.pc-(callee.pc-BitVec.ofNat 64 0x240)).toNat < 0x348) ∨
      ((Rlp.Baseline.Function.measure = .encodeSize ∨ Rlp.Baseline.Function.measure = .encode) ∧ _) at h
    rw [measureBase] at h
    exact .inr ⟨.inr rfl, by simpa using h⟩
  · exact .inl (toOffset (bodyProfile base frame items data scratch out itemsOffset dataOffset records bytes e body).2)
  · exact .inl (toOffset (exitSites base frame e exit))

end Rlp.ARM64
