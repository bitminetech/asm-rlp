import RlpProofs.ARM64.DecodeEvents
import RlpProofs.ARM64.MeasureAccess

namespace Rlp.ARM64
open Rlp.Baseline (Event)
open Rlp.Reference

/-- A block remains within the linked decoder and the incoming SP, with its
actual fetched bytes and the read and write domains specified by the caller. -/
structure DecodeBlock (base sp : Addr) (read write : Addr → Prop) (events : List Event) : Prop where
  located : ∀ e ∈ events, (e.pc-base).toNat+4 ≤ 0x234 ∧ e.fetched = measureByteRange e.pc 4 ∧ e.sp = sp
  reads : ReadsFrom events read
  writes : WritesTo events write

theorem DecodeBlock.empty (base sp : Addr) (read write : Addr → Prop) : DecodeBlock base sp read write [] := by
  exact ⟨by simp,by simp [ReadsFrom],by simp [WritesTo]⟩

theorem DecodeBlock.append {base sp read write left right}
    (a : DecodeBlock base sp read write left) (b : DecodeBlock base sp read write right) :
    DecodeBlock base sp read write (left++right) := by
  refine ⟨?_,a.reads.append b.reads,writes_append a.writes b.writes⟩
  intro e member
  exact (List.mem_append.mp member).elim (a.located e) (b.located e)

@[simp] theorem decode_offset (base disp : Addr) : base+disp-base = disp := by rw [BitVec.add_comm base,BitVec.add_sub_cancel]

theorem DecodeBlock.cons {base sp read write e tail}
    (one : DecodeBlock base sp read write [e]) (rest : DecodeBlock base sp read write tail) :
    DecodeBlock base sp read write (e::tail) := one.append rest

theorem DecodeBlock.single {base sp read write pc} {rs ws : List Addr}
    (room : (pc-base).toNat+4 ≤ 0x234) (reads : ∀ x ∈ rs, read x) (writes : ∀ x ∈ ws, write x) :
    DecodeBlock base sp read write [{measureEvent pc sp rs with writes := ws}] := by
  constructor
  · intro e he; obtain rfl := List.mem_singleton.mp he; exact ⟨room,rfl,rfl⟩
  · intro e he; obtain rfl := List.mem_singleton.mp he; exact reads
  · intro e he; obtain rfl := List.mem_singleton.mp he; exact writes

theorem DecodeBlock.scalar {base sp read write pc} (room : (pc-base).toNat+4 ≤ 0x234) :
    DecodeBlock base sp read write [measureEvent pc sp] :=
  single room (by simp) (by simp)

theorem DecodeBlock.load {base sp read write pc} {rs : List Addr}
    (room : (pc-base).toNat+4 ≤ 0x234) (reads : ∀ x ∈ rs, read x) :
    DecodeBlock base sp read write [measureEvent pc sp rs] :=
  single room reads (by simp)

theorem DecodeBlock.straight {base sp read write pc} (n : Nat) (room : (pc-base).toNat+4*n ≤ 0x234) :
    DecodeBlock base sp read write (decodeStraight pc sp n) := by
  induction n generalizing pc with
  | zero => exact empty _ _ _ _
  | succ n ih =>
    have diff : pc+4-base = (pc-base)+4 := by simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm (4 : Addr)]
    have off : ((pc+4)-base).toNat = (pc-base).toNat+4 := by
      rw [diff,BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change (pc-base).toNat+4 < 2^64; omega)
    exact (scalar (by omega : (pc-base).toNat+4 ≤ 0x234)).append (ih (pc := pc+4) (by rw [off]; omega))

theorem DecodeBlock.access {base sp read write allowed prior events}
    (b : DecodeBlock base sp read write events) (ready : ∀ x, read x → allowed x ∨ x ∈ prior) :
    AccessTrace allowed write prior events := by
  induction events generalizing prior with
  | nil => trivial
  | cons e rest ih =>
    refine ⟨fun x h => ready x (b.reads e List.mem_cons_self x h),b.writes e List.mem_cons_self,?_⟩
    apply ih ⟨fun ev h => b.located ev (List.mem_cons_of_mem _ h),
      fun ev h => b.reads ev (List.mem_cons_of_mem _ h),fun ev h => b.writes ev (List.mem_cons_of_mem _ h)⟩
    intro x hx
    exact (ready x hx).imp_right (fun member => List.mem_append.mpr (Or.inr member))

/-- Every fetched byte remains within the decoder and every fetched word is
the linked word, even when the original placement wraps at the top of memory. -/
theorem decode_site_pc {base a : Addr} : base+BitVec.ofNat 64 (a-base).toNat = a := by
  rw [BitVec.ofNat_toNat]
  change base+(a-base) = a
  rw [BitVec.add_comm base,BitVec.sub_add_cancel]

end Rlp.ARM64
