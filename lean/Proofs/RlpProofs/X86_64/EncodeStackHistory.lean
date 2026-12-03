import RlpProofs.X86_64.EncodePrologueTrace
import RlpProofs.X86_64.EncodeSizeStackTrace
import RlpProofs.X86_64.EncodeRestore
import RlpProofs.X86_64.TraceMemory

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline

private theorem delta {stack : Region} {n : Nat} (small : n < 2^64) :
    (stack.base + BitVec.ofNat 64 n - stack.base).toNat = n := by
  rw [BitVec.add_comm stack.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem stack_mark_has_no_data {stack : Region} {base : Val} {off width sp : Nat}
    {tail : List Rlp.Baseline.Event} (small : sp < 2^64) (fits : sp ≤ stack.bytes) :
    StackAccess stack (stackEvent (stack.base + BitVec.ofNat 64 sp) (traceMark base off width)).public tail := by
  have bound : ((stack.base + BitVec.ofNat 64 sp) - stack.base).toNat ≤ stack.bytes := by rw [delta (stack := stack) small]; exact fits
  exact ⟨bound, fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem stack_mark_push {stack : Region} {base : Val} {off width sp target : Nat}
    {tail : List Rlp.Baseline.Event}
    (valid : stack.Valid) (small : sp < 2^64) (fits : sp ≤ stack.bytes)
    (room : target+8 ≤ stack.bytes)
    (next : (tail.head?.map (fun e => (e.sp-stack.base).toNat)).getD stack.bytes ≤ target) :
    StackAccess stack
      (stackEvent (stack.base + BitVec.ofNat 64 sp) (traceMark base off width
        [⟨.write,stack.base + BitVec.ofNat 64 target,8⟩])).public tail := by
  have bound : ((stack.base + BitVec.ofNat 64 sp) - stack.base).toNat ≤ stack.bytes := by rw [delta (stack := stack) small]; exact fits
  refine ⟨bound, ?_⟩
  intro a member _
  change a ∈ (Access.mk .write (stack.base + BitVec.ofNat 64 target) 8).addresses at member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have lane : i < 8 := List.mem_range.mp hi
  have sum : stack.base.toNat + stack.bytes ≤ 2^64 := valid
  rw [delta (show target+i < 2^64 by omega)]
  exact Nat.le_trans (Nat.min_le_right ..) (by omega)

set_option maxRecDepth 12000 in
/-- All seven native pushes access the frame at their new stack cursor.
The intervening argument setup only changes registers. -/
theorem encode_prologue_stack (base : Val) {stack : Region}
    (size : stack.bytes = 72) (valid : stack.Valid)
    {middle suffix : List Rlp.Baseline.Event} {first : Rlp.Baseline.Event}
    (start : middle = first::suffix) (atBase : first.sp = stack.base)
    (rest : StackTrace stack middle) :
    StackTrace stack (((encodeSaveTrace base (stack.base+64) ++ encodeSetupTrace base (stack.base+64)).map
      Event.public) ++ middle) := by
  subst middle
  have shift (n : Nat) (range : n ≤ 64) :
      stack.base + 64 - BitVec.ofNat 64 n = stack.base + BitVec.ofNat 64 (64-n) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    apply congrArg (stack.base + ·)
    have eq : (64 : Val) + -BitVec.ofNat 64 n = (64 : Val) - BitVec.ofNat 64 n := by
      rw [BitVec.sub_eq_add_neg]
    have small : n < 2^64 := by omega
    have bound : BitVec.ofNat 64 n ≤ 64#64 := by
      rwa [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    apply BitVec.eq_of_toNat_eq
    calc
      _ = ((64 : Val) - BitVec.ofNat 64 n).toNat := congrArg BitVec.toNat eq
      _ = (64 : Val).toNat - (BitVec.ofNat 64 n).toNat := BitVec.toNat_sub_of_le bound
      _ = _ := by
        have val : (BitVec.ofNat 64 n).toNat = n := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
        rw [val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64-n < 2^64 by omega)]
        rfl
  have sh (n : Nat) (range : n ≤ 64) : (stack.base+64 - OfNat.ofNat n : Val) =
      stack.base + BitVec.ofNat 64 (64-n) := shift n range
  simp only [encodeSaveTrace, encodeSetupTrace, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, StackTrace, sh 8 (by decide), sh 16 (by decide), sh 24 (by decide),
    sh 32 (by decide), sh 40 (by decide), sh 48 (by decide), sh 56 (by decide), sh 64 (by decide)]
  have nextAt {base : Val} {off width sp : Nat} {data : List Access}
      {suffix : List Rlp.Baseline.Event} (small : sp < 2^64) :
      (((stackEvent (stack.base+BitVec.ofNat 64 sp) (traceMark base off width data)).public :: suffix).head?.map
        (fun e => (e.sp-stack.base).toNat)).getD stack.bytes = sp := delta small
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rest⟩
  all_goals first
    | exact stack_mark_has_no_data (by decide) (by rw [size]; decide)
    | apply stack_mark_push valid (by decide) (by rw [size]; decide) (by rw [size]; decide)
      first
      | rw [nextAt (by decide)]
      | change (first.sp-stack.base).toNat ≤ _
        rw [atBase, BitVec.sub_self]
      decide

/-- The actual epilogue reads each saved slot at the current cursor. -/
theorem encode_restore_stack (base : Val) {stack : Region} (size : stack.bytes = 72) :
    StackTrace stack ((encodeRestoreTrace base (stack.base+8)).map Event.public) := by
  have safeWord (off width slot : Nat) (slotFit : slot < 2^64) (before : slot ≤ stack.bytes)
      (tail : List Rlp.Baseline.Event) :
      StackAccess stack (stackEvent (stack.base+BitVec.ofNat 64 slot)
        (traceMark base off width [⟨.read,stack.base+BitVec.ofNat 64 slot,8⟩])).public tail := by
    have cursor := delta (stack := stack) slotFit
    refine ⟨?_, ?_⟩
    · change (stack.base+BitVec.ofNat 64 slot-stack.base).toNat ≤ _
      rwa [cursor]
    · intro address lane _
      change address ∈ (Access.mk .read (stack.base+BitVec.ofNat 64 slot) 8).addresses at lane
      obtain ⟨n, bound, rfl⟩ := List.mem_map.mp lane
      have nSmall : n < 8 := List.mem_range.mp bound
      have space : slot+n < 2^64 := by omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, delta space]
      change min (stack.base+BitVec.ofNat 64 slot-stack.base).toNat _ ≤ slot+n
      rw [cursor]
      exact Nat.le_trans (Nat.min_le_left ..) (by omega)
  have plus (d : Nat) : stack.base + 8 + BitVec.ofNat 64 d = stack.base + BitVec.ofNat 64 (8+d) := by
    change stack.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 d = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [encodeRestoreTrace, List.map_cons, List.map_nil, StackTrace, plus]
  refine ⟨stack_mark_has_no_data (by decide) (by rw [size]; decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals exact safeWord _ _ _ (by decide) (by rw [size]; decide) _

/-- While the forward writer uses the fixed ABI cursor, none of its data
accesses touch the stack. -/
theorem encode_fixed_cursor_stack {stack : Region} {events : List Event} {tail : List Rlp.Baseline.Event}
    (size : stack.bytes = 72)
    (apart : ∀ a ∈ traceReads events ++ traceWrites events, ¬stack.Contains a)
    (ready : StackTrace stack tail) :
    StackTrace stack (((events.map (stackEvent (stack.base+8))).map Event.public) ++ tail) := by
  induction events with
  | nil => exact ready
  | cons e later ih =>
    refine ⟨⟨?_, ?_⟩, ih ?_⟩
    · change (stack.base+BitVec.ofNat 64 8-stack.base).toNat ≤ stack.bytes
      rw [delta (by decide), size]
      decide
    · intro a h inside
      change a ∈ e.public.reads ++ e.public.writes at h
      exact False.elim (apart a (by
        rcases List.mem_append.mp h with rd | wr
        · exact List.mem_append_left _ (List.mem_append_left _ rd)
        · exact List.mem_append_right _ (List.mem_append_left _ wr)) inside)
    · intro a h
      apply apart
      rcases List.mem_append.mp h with rd | wr
      · exact List.mem_append_left _ (List.mem_append_right _ rd)
      · exact List.mem_append_right _ (List.mem_append_right _ wr)

end Rlp.X86_64
