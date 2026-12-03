import RlpProofs.ARM64.DecodeHeaderAccess
import RlpProofs.ARM64.DecodeTableAccess

namespace Rlp.ARM64

set_option maxHeartbeats 1500000
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)

structure DecodeAccess (a : DecodeAddresses) (read write : Addr → Prop) (prior : List Addr)
    (trace : List Event) : Prop where
  located : ∀ e ∈ trace, (e.pc-a.base).toNat+4 ≤ 0x234 ∧ e.fetched = measureByteRange e.pc 4 ∧ e.sp = a.sp
  grants : AccessTrace read write prior trace

theorem DecodeBlock.certify {a : DecodeAddresses} {read write prior trace}
    (h : DecodeBlock a.base a.sp read write trace) : DecodeAccess a read write prior trace :=
  ⟨h.located,h.access (fun _ v => .inl v)⟩

private theorem DecodeAccess.chain {a read write prior first last}
    (x : DecodeAccess a read write prior first)
    (y : DecodeAccess a read write (first.flatMap (·.writes) ++ prior) last) :
    DecodeAccess a read write prior (first++last) :=
  ⟨fun e h => (List.mem_append.mp h).elim (x.located e) (y.located e),x.grants.append y.grants⟩

theorem DecodeAccess.append {a read write prior first last}
    (x : DecodeAccess a read write prior first) (y : DecodeAccess a read write prior last) :
    DecodeAccess a read write prior (first++last) :=
  x.chain ⟨y.located,y.grants.prior_mono (fun _ h => List.mem_append.mpr (.inr h))⟩

def DecodeSlotsReady (table : Addr) (count : Nat) (prior : List Addr) : Prop :=
  ∀ i, i < count → ∀ x, DecodeByte table (slotOffset i) 32 x → x ∈ prior

private theorem DecodeSlotsReady.grow {a : DecodeAddresses} {prior i} (ready : DecodeSlotsReady a.table i prior)
    (k : Kind) : DecodeSlotsReady a.table (i+1) ((storeEvents a k i).flatMap (·.writes) ++ prior) := by
  intro j lt x byte
  apply List.mem_append.mpr
  by_cases same : j = i
  · subst j; exact .inl (emit_initializes a k i byte)
  · exact .inr (ready j (by omega) _ byte)

private theorem check_access {a : DecodeAddresses} {read write prior} :
    DecodeAccess a read write prior (checkEvents a) :=
  (DecodeBlock.straight _ (by simp [checkEvents] : (a.base+0x1b8-a.base).toNat+4*2 ≤ 0x234)).certify

/-- Each read is either an input byte or belongs to an earlier STP, including
when closing and restoring nested lists. Every table write has a matching
reference-directed operation. -/
theorem scan_access (a : DecodeAddresses) (input : ByteArray) (cap pos stop : Nat) (bound : stop ≤ input.size)
    (within : pos ≤ stop) (fs : List (Frame input.size)) (count : Nat) (nested : NestedExtents stop fs)
    (openSlots : ∀ f ∈ fs, f.index < count) (read write : Addr → Prop) (prior : List Addr)
    (wire : ∀ j, j < input.size → read (a.wire+BitVec.ofNat 64 j)) (ready : DecodeSlotsReady a.table count prior)
    (stores : ∀ op ∈ scanWrites input cap pos stop bound fs count, ∀ x, DecodeWrite.touches a.table op x → write x) :
    DecodeAccess a read write prior (scanEvents a input cap pos stop bound fs count) := by
  rw [scanEvents.eq_def]
  rw [scanWrites.eq_def] at stores
  split
  next here =>
    rw [dif_pos here] at stores
    apply DecodeAccess.append (header_event_access here bound fs.isEmpty wire).certify
    cases parsed : readHeader input pos stop here bound fs.isEmpty with
    | error err => exact (DecodeBlock.empty _ _ _ _).certify
    | ok head =>
      by_cases full : count ≥ cap
      · simp only [if_pos full]
        apply DecodeBlock.certify
        apply DecodeBlock.straight
        cases head.kind <;> simp [slotGuardAt]
      simp only [if_neg full]
      simp only [parsed,if_neg full] at stores
      cases hk : head.kind with
      | bytes =>
        have progress := head.progress
        have inside := head.inside
        split at stores <;> try (rename_i other; rw [hk] at other; contradiction)
        have emit := (emit_block a .bytes count (read := read) (stores (.record count (linkedRecord head fs)) List.mem_cons_self)).certify (prior := prior)
        simp only [List.append_assoc]
        apply emit.chain
        apply DecodeAccess.append check_access
        exact scan_access a input cap _ stop bound head.inside fs (count+1) nested
          (fun f h => (openSlots f h).trans_le (Nat.le_succ _)) read write _ wire (ready.grow .bytes)
          (fun op h => stores _ (List.mem_cons_of_mem _ h))
      | list =>
        have progress := head.listProgress hk
        have inside := head.inside
        split at stores <;> try (rename_i other; rw [hk] at other; contradiction)
        have emit := (emit_block a .list count (read := read) (stores (.record count (linkedRecord head fs)) List.mem_cons_self)).certify (prior := prior)
        simp only [List.append_assoc]
        apply emit.chain
        apply DecodeAccess.append check_access
        apply scan_access a input cap head.start (head.start+head.length) (head.inside.trans bound) (by omega)
          (⟨count,stop,bound⟩::fs) (count+1) (nested.push parsed) _ read write _ wire (ready.grow .list)
          (fun op h => stores _ (List.mem_cons_of_mem _ h))
        intro f member
        rcases List.mem_cons.mp member with rfl | older
        · exact Nat.lt_succ_self _
        · exact (openSlots _ older).trans_le (Nat.le_succ _)
  next ended =>
    rw [dif_neg ended] at stores
    apply DecodeAccess.append (DecodeBlock.straight _ (by simp)).certify
    cases fs with
    | nil => exact (publish_block a (stores (.publish count) (List.mem_singleton_self _))).certify
    | cons f rest =>
      have earlier := ready f.index (openSlots f List.mem_cons_self)
      have closed := pop_block a f.index (read := fun x => x ∈ prior) earlier
        (stores (.close f.index count) List.mem_cons_self)
      apply DecodeAccess.append (⟨closed.located,closed.access (fun _ member => .inr member)⟩ :
        DecodeAccess a read write prior (closeEvents a f.index))
      have outer := nested.pop
      cases rest with
      | nil =>
        have last : ¬pos < f.stop := by have := outer.2.1 rfl; omega
        have publish : .publish count ∈ scanWrites input cap pos f.stop f.bound [] count := by
          rw [scanWrites.eq_def,dif_neg last]; exact List.mem_singleton_self _
        exact (publish_block a (stores _ (List.mem_cons_of_mem _ publish))).certify
      | cons g gs =>
        have restored := restore_block a g.index (write := write) (read := fun x => x ∈ prior)
          (ready g.index (openSlots g (List.mem_cons_of_mem _ List.mem_cons_self)))
        simp only [List.append_assoc]
        apply DecodeAccess.append (⟨restored.located,restored.access (fun _ h => .inr h)⟩ :
          DecodeAccess a read write prior (restoreEvents a.base a.sp a.table g.index))
        apply DecodeAccess.append check_access
        exact scan_access a input cap pos f.stop f.bound (within.trans outer.1) (g::gs) count outer.2.2
          (fun k h => openSlots k (List.mem_cons_of_mem _ h)) read write prior wire ready
          (fun op h => stores op (List.mem_cons_of_mem _ h))
termination_by (input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp_all
    | apply Prod.Lex.left; omega

end Rlp.ARM64
