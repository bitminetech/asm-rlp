import RlpProofs.X86_64.DecodeFrame
import RlpProofs.X86_64.EncodeSizeStackTrace

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

private theorem decode_rank (base : Val) (n : Nat) (fits : n < 2 ^ 64) :
    (base + BitVec.ofNat 64 n - base).toNat = n := by
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

private theorem decode_stack_event {stack : Region} {base : Val}
    {pc width cursor slot : Nat} {kind : AccessKind} {rest : List Rlp.Baseline.Event}
    (kindOK : kind ≠ .fetch)
    (fromOK : cursor ≤ stack.bytes) (small : cursor < 2 ^ 64)
    (live : min cursor ((rest.head?.map (fun next => (next.sp - stack.base).toNat)).getD stack.bytes) ≤ slot)
    (slotOK : slot + 8 ≤ stack.bytes) (valid : stack.Valid) :
    StackAccess stack (stackEvent (stack.base + BitVec.ofNat 64 cursor)
      (traceMark base pc width [⟨kind, stack.base + BitVec.ofNat 64 slot, 8⟩])).public rest := by
  have sp : ((stack.base + BitVec.ofNat 64 cursor) - stack.base).toNat = cursor :=
    decode_rank stack.base cursor small
  refine ⟨by change ((stack.base + BitVec.ofNat 64 cursor) - stack.base).toNat ≤ _; rwa [sp], ?_⟩
  intro a member _
  have lane : a ∈ (Access.mk kind (stack.base + BitVec.ofNat 64 slot) 8).addresses := by
    cases kind <;> first | contradiction | exact member
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp lane
  have hj : j < 8 := List.mem_range.mp inside
  have bound : stack.base.toNat + stack.bytes ≤ 2 ^ 64 := valid
  change min _ _ ≤ ((stack.base + BitVec.ofNat 64 slot + BitVec.ofNat 64 j) - stack.base).toNat
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, decode_rank _ _ (by omega)]
  change min ((stack.base + BitVec.ofNat 64 cursor - stack.base).toNat) _ ≤ _
  rw [sp]
  omega

private theorem decode_stack_next {stack : Region} {e : Rlp.Baseline.Event} {rest : List Rlp.Baseline.Event}
    {cursor slot : Nat} (sp : e.sp = stack.base + BitVec.ofNat 64 slot) (bounded : slot < 2 ^ 64) :
    min cursor (((e :: rest).head?.map (fun next => (next.sp - stack.base).toNat)).getD stack.bytes) ≤ slot := by
  change min cursor ((e.sp - stack.base).toNat) ≤ slot
  rw [sp, decode_rank _ _ bounded]
  exact Nat.min_le_right _ _

private theorem decode_stack_current {stack : Region} {rest : List Rlp.Baseline.Event} {slot : Nat} :
    min slot ((rest.head?.map (fun next => (next.sp - stack.base).toNat)).getD stack.bytes) ≤ slot :=
  Nat.min_le_left _ _

theorem decode_restore_stack (base : Val) {stack : Region} (bytes : stack.bytes = 56)
    (valid : stack.Valid) : StackTrace stack ((decodeRestoreTrace base stack.base).map Event.public) := by
  simp only [decodeRestoreTrace, List.map_cons, List.map_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    apply decode_stack_event (kindOK := by decide) (valid := valid) <;>
      first | exact decode_stack_current | rw [bytes]; decide | decide

theorem decode_save_stack (base : Val) {stack : Region} (bytes : stack.bytes = 56) (valid : stack.Valid)
    {first : Rlp.Baseline.Event} {rest : List Rlp.Baseline.Event}
    (atBase : first.sp = stack.base) (tail : StackTrace stack (first :: rest)) :
    StackTrace stack ((decodeSaveTrace base (stack.base + 48)).map Event.public ++ first :: rest) := by
  have d8 : stack.base + (48 : Val) - 8 = stack.base + BitVec.ofNat 64 40 :=
    decode_stack_offset (stack := stack) 8 (by decide)
  have d16 : stack.base + (48 : Val) - 16 = stack.base + BitVec.ofNat 64 32 :=
    decode_stack_offset (stack := stack) 16 (by decide)
  have d24 : stack.base + (48 : Val) - 24 = stack.base + BitVec.ofNat 64 24 :=
    decode_stack_offset (stack := stack) 24 (by decide)
  have d32 : stack.base + (48 : Val) - 32 = stack.base + BitVec.ofNat 64 16 :=
    decode_stack_offset (stack := stack) 32 (by decide)
  have d40 : stack.base + (48 : Val) - 40 = stack.base + BitVec.ofNat 64 8 :=
    decode_stack_offset (stack := stack) 40 (by decide)
  have d48 : stack.base + (48 : Val) - 48 = stack.base + BitVec.ofNat 64 0 :=
    decode_stack_offset (stack := stack) 48 (by decide)
  unfold decodeSaveTrace
  rw [d8, d16, d24, d32, d40, d48]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, tail⟩
  all_goals
    apply decode_stack_event (kindOK := by decide) (valid := valid) <;>
    first
    | apply decode_stack_next <;> first | rfl | simpa using atBase | decide
    | rw [bytes]; decide
    | decide

end Rlp.X86_64
