import RlpProofs.RISCV64.EncodeBodyResult
import RlpProofs.RISCV64.EncodeBodySP

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

private def BodySites (sites : List MeasureEventSite) : Prop :=
  sites.all (fun s => decide (0 < s.offset ∧ s.offset < 0x150)) = true

private theorem joined {xs ys : List MeasureEventSite} (x : BodySites xs) (y : BodySites ys) :
    BodySites (xs ++ ys) := by
  simpa only [BodySites, List.all_append, Bool.and_eq_true] using And.intro x y

private theorem branch {c : Prop} [Decidable c] {xs ys : List MeasureEventSite}
    (x : BodySites xs) (y : BodySites ys) : BodySites (if c then xs else ys) := by
  split <;> assumption

private theorem copy_loop (src dst : Addr) (n : Nat) : BodySites (encodeCopyTraceSites src dst n) := by
  induction n generalizing src dst with
  | zero => rfl
  | succ n ih => exact joined rfl (ih _ _)

private theorem copy_finish (src dst : Addr) (n : Nat) : BodySites (encodeCopyFinishEvents src dst n) :=
  joined rfl (branch rfl (joined (copy_loop _ _ _) rfl))

private theorem digits (stream : EncodeDigitStream) (dst : Addr) (n : Nat) :
    BodySites (stream.traceSites dst n) := by
  induction n generalizing dst with
  | zero => rfl
  | succ n ih => exact joined (by cases stream <;> rfl) (ih _)

private theorem digit_prefix (stream : EncodeDigitStream) (dst : Addr) (n : Nat) :
    BodySites (stream.prefixTraceSites dst n) :=
  joined (by cases stream <;> rfl) (digits _ _ _)

private theorem byte_width (n : Nat) : BodySites (encodeByteWidthTraceSites n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact joined rfl ih

private theorem list_width (total guess n : Nat) : BodySites (encodeListWidthTraceSites total guess n) := by
  induction n generalizing guess with
  | zero => rfl
  | succ n ih => exact joined rfl (branch rfl (joined rfl (branch rfl (joined rfl (ih _)))))

private theorem nonliteral (src dst : Addr) (n : Nat) : BodySites (encodeNonrawLeafTraceSites src dst n) := by
  unfold encodeNonrawLeafTraceSites
  refine joined (by rfl) ?_
  apply branch
  · exact joined rfl (copy_finish _ _ _)
  · exact joined (joined rfl (byte_width _)) (joined (digit_prefix _ _ _) (copy_finish _ _ _))

private theorem leaf (record src dst : Addr) (n : Nat) (raw : Bool) :
    BodySites (encodeLeafBodyTraceSites record src dst n raw) := by
  unfold encodeLeafBodyTraceSites encodeLeafAfterLoadTraceSites
  exact joined rfl (branch (joined rfl (branch rfl (nonliteral _ _ _))) (nonliteral _ _ _))

private theorem list_record (len dst : Addr) (n : Nat) : BodySites (encodeListBodyTraceSites len dst n) := by
  unfold encodeListBodyTraceSites
  exact joined rfl (branch rfl (joined (joined rfl (list_width _ _ _)) (digit_prefix _ _ _)))

private theorem iteration (items data scratch out : Region) (io bo : Nat) (rs : Array Record)
    (bytes : ByteArray) (i : Nat) : BodySites (encodeIterationTraceSites items data scratch out io bo rs bytes i) := by
  unfold encodeIterationTraceSites
  refine joined ?_ (by rfl)
  unfold encodeRecordTraceSites
  dsimp only
  refine joined (by rfl) ?_
  split
  · apply leaf
  · apply list_record

private theorem traversal (plan : Nat → List MeasureEventSite) (inBody : ∀ i, BodySites (plan i))
    (i n : Nat) : BodySites (encodeTraversalTraceSites plan i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact joined (inBody i) (ih _)

private theorem admission (scratch out : Region) (rs : Array Record) (bytes : ByteArray) :
    BodySites (encodeGateTraceSites scratch out rs bytes) := by
  unfold encodeGateTraceSites
  split
  · rfl
  · unfold encoderAdmissionEvents
    exact joined rfl (branch rfl (joined rfl (branch rfl (joined rfl (branch rfl rfl)))))

theorem encode_body_trace_offsets (items data scratch out : Region) (io bo : Nat)
    (rs : Array Record) (bytes : ByteArray) :
    ∀ site ∈ encodeBodyTraceSites items data scratch out io bo rs bytes,
      0 < site.offset ∧ site.offset < 0x150 := by
  have all : BodySites (encodeBodyTraceSites items data scratch out io bo rs bytes) := by
    unfold encodeBodyTraceSites
    apply joined (admission _ _ _ _)
    split
    · rfl
    · exact joined rfl (joined (traversal _ (iteration _ _ _ _ _ _ _ _) _ _) rfl)
  exact fun site here => of_decide_eq_true (List.all_eq_true.mp all site here)

theorem encode_body_stack_cursor {base : Addr} {initial final : CPU} {rows : List (CPU × Op)}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (path : ControlPath .encode base initial rows final)
    (observed : blockObservations rows = (encodeBodyTraceSites items data scratch out io bo rs bytes).map
      (MeasureEventSite.atBase (Routine.encode.address base))) :
    ∀ e ∈ rows.map (fun row => observation row.2 row.1), e.sp = initial.reg 2#5 := by
  have all := path.encode_body_observed_sp (by
    intro event seen
    rw [observed] at seen
    obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
    have ⟨lo, hi⟩ := encode_body_trace_offsets _ _ _ _ _ _ _ _ site member
    let code := Routine.encode.address base
    change code + BitVec.ofNat 64 site.offset ≠ code ∧ code + BitVec.ofNat 64 site.offset ≠ code + 0x150#64
    have small : site.offset < 2^64 := by omega
    constructor
    · intro same
      have eq := congrArg (fun a : Addr => (a - code).toNat) same
      simp only [BitVec.add_comm code, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
        BitVec.sub_self, BitVec.toNat_zero] at eq
      omega
    · intro same
      have eq := congrArg (fun a : Addr => (a - code).toNat) same
      simp only [BitVec.add_comm code, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at eq
      omega)
  intro e seen
  obtain ⟨row, there, rfl⟩ := List.mem_map.mp seen
  exact all row there

#print axioms encode_body_trace_offsets
#print axioms encode_body_stack_cursor

end Rlp.RISCV64
