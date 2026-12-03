import RlpProofs.DecoderRecords

namespace Rlp.Reference

/-- The list link temporarily occupies the subtree-count word in the actual
output record. The unsigned all-ones value denotes the empty list stack. -/
def parentLink : List (Frame n) → Nat
  | [] => wordLimit-1
  | f :: _ => f.index

private def openLink (i : Nat) : List (Frame n) → Option Nat
  | [] => none
  | f :: rest => if i = f.index then some (parentLink rest) else openLink i rest

private def withLink : Option Nat → Record → Record
  | none, r => r
  | some p, r => {r with items := p}

/-- Newer open lists follow older open lists in the preorder table. -/
private def orderedFrames : List (Frame n) → Nat → Prop
  | [], _ => True
  | f :: rest, upper => f.index < upper ∧ orderedFrames rest f.index

/-- The logical scan owns the extent of every open list. The concrete table
stores the information needed to recover that extent when closing a child. -/
private def frameEnds (rs : Array Record) (stop : Nat) : List (Frame n) → Prop
  | [] => stop = n
  | f :: rest =>
    (∃ r, rs[f.index]? = some r ∧ r.kind = .list ∧ r.offset + r.length = stop) ∧
      frameEnds rs f.stop rest

structure DecoderStack (logical physical : Array Record) (stop : Nat) (fs : List (Frame n)) : Prop where
  size : physical.size = logical.size
  records : ∀ i, physical[i]? = logical[i]?.map (withLink (openLink i fs))
  ordered : orderedFrames fs logical.size
  ends : frameEnds logical stop fs

private theorem ordered_weaken {fs : List (Frame n)} {a b} (h : orderedFrames fs a) (le : a ≤ b) :
    orderedFrames fs b := by cases fs <;> simp_all [orderedFrames] <;> omega

private theorem no_link_above {fs : List (Frame n)} {a i} (ordered : orderedFrames fs a) (lo : a ≤ i) :
    openLink i fs = none := by
  induction fs generalizing a with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨before, older⟩ := ordered
    simp [openLink, show i ≠ f.index by omega, ih older (by omega)]

private theorem frameEnds_congr {rs rs' : Array Record} {stop bound} {fs : List (Frame n)}
    (ends : frameEnds rs stop fs) (ordered : orderedFrames fs bound)
    (kept : ∀ i, i < bound → rs'[i]? = rs[i]?) : frameEnds rs' stop fs := by
  induction fs generalizing stop bound with
  | nil => exact ends
  | cons f rest ih =>
    obtain ⟨earlier,older⟩ := ordered
    obtain ⟨⟨r,read,kind,span⟩,oldEnds⟩ := ends
    exact ⟨⟨r,(kept _ earlier).trans read,kind,span⟩, ih oldEnds older (fun j h => kept _ (by omega))⟩

private theorem push_lookup (rs : Array Record) (r : Record) (i : Nat) :
    (rs.push r)[i]? = if i = rs.size then some r else rs[i]? := by
  simp [Array.getElem?_push]

theorem DecoderStack.empty (n : Nat) : DecoderStack #[] #[] n ([] : List (Frame n)) := by
  exact ⟨rfl, by intro i; simp, trivial,rfl⟩

theorem DecoderStack.complete (h : DecoderStack a b stop ([] : List (Frame n))) : b = a := by
  apply Array.ext h.size
  intro i hb ha
  have reads := h.records i
  simpa [Array.getElem?_eq_getElem hb, Array.getElem?_eq_getElem ha, openLink, withLink] using reads

theorem DecoderStack.pushBytes (h : DecoderStack a b stop fs) (off len : Nat) :
    DecoderStack (a.push ⟨.bytes,off,len,1⟩) (b.push ⟨.bytes,off,len,1⟩) stop fs := by
  refine ⟨by simp [h.size], ?_, ordered_weaken h.ordered (by simp), ?_⟩
  · intro i
    rw [push_lookup, push_lookup, h.size]
    split
    next eq => simp [no_link_above h.ordered (by omega : a.size ≤ i), withLink]
    next => exact h.records i
  · apply frameEnds_congr h.ends h.ordered
    intro i less
    rw [push_lookup, if_neg (Nat.ne_of_lt less)]

theorem DecoderStack.pushList {stop : Nat} {fs : List (Frame n)} (h : DecoderStack a b stop fs)
    (off len : Nat) (bound : stop ≤ n) :
    DecoderStack (a.push ⟨.list,off,len,1⟩) (b.push ⟨.list,off,len,parentLink fs⟩)
      (off+len) (⟨a.size,stop,bound⟩ :: fs) := by
  refine ⟨by simp [h.size], ?_, ⟨by simp,h.ordered⟩, ?_⟩
  · intro i
    rw [push_lookup, push_lookup, h.size]
    split
    next eq => simp [openLink, eq, withLink]
    next ne => simpa [openLink, ne] using h.records i
  · refine ⟨⟨⟨.list,off,len,1⟩,by simp,rfl,rfl⟩, frameEnds_congr h.ends h.ordered ?_⟩
    intro i less
    rw [push_lookup, if_neg (Nat.ne_of_lt less)]

/-- Closing an open list reads precisely the parent link stored at its index,
then replaces the transient word by the final subtree record count. -/
theorem DecoderStack.pop {f : Frame n} {fs : List (Frame n)} (h : DecoderStack a b stop (f::fs)) :
    (∃ r, b[f.index]? = some r ∧ r.kind = .list ∧ r.items = parentLink fs ∧ r.offset+r.length = stop) ∧
      DecoderStack (a.modify f.index fun r => {r with items := a.size-f.index})
        (b.modify f.index fun r => {r with items := b.size-f.index}) f.stop fs := by
  obtain ⟨⟨r, read, kind, span⟩, oldEnds⟩ := h.ends
  obtain ⟨inRange,older⟩ := h.ordered
  have atIndex := h.records f.index
  simp [openLink, read, withLink] at atIndex
  refine ⟨⟨_,atIndex,kind,rfl,span⟩, ⟨by simp [h.size], ?_, ?_, ?_⟩⟩
  · intro i
    by_cases eq : i = f.index
    · subst i
      simp [Array.getElem?_modify, read, atIndex, no_link_above older (Nat.le_refl _), withLink, h.size]
    · simpa [Array.getElem?_modify, Ne.symm eq, openLink, eq] using h.records i
  · simp only [Array.size_modify]
    exact ordered_weaken older (Nat.le_of_lt inRange)
  · apply frameEnds_congr oldEnds older
    intro i before
    simp [Array.getElem?_modify, show f.index ≠ i by omega]

/-- The reopened parent's encoded end can be recovered from its two payload
fields regardless of the transient link in its own subtree-count field. -/
theorem DecoderStack.parentEnd {f : Frame n} {fs : List (Frame n)} (h : DecoderStack a b stop (f::fs)) :
    ∃ r, b[f.index]? = some r ∧ r.offset+r.length = stop := by
  obtain ⟨⟨r,found,_,_,span⟩,_⟩ := h.pop
  exact ⟨r,found,span⟩

/-- A real index in a caller-sized table cannot collide with the all-ones
empty-stack sentinel. The bound comes from the accessible byte extent. -/
theorem DecoderStack.link_sentinel {fs : List (Frame n)} (h : DecoderStack a b stop fs)
    {capacity : Nat} (fits : a.size ≤ recordsThatFit capacity) (word : capacity < wordLimit) :
    parentLink fs = wordLimit-1 ↔ fs = [] := by
  cases fs with
  | nil => simp [parentLink]
  | cons f rest =>
    have before := h.ordered.1
    simp only [parentLink, List.cons_ne_nil, iff_false]
    unfold recordsThatFit at fits
    unfold wordLimit at word ⊢
    omega

private theorem scan_fits {input : ByteArray} {cap pos limit : Nat} {bound : limit ≤ input.size}
    {stack : List (Frame input.size)} {rs out : Array Record}
    (space : rs.size ≤ cap) (ok : scan input cap pos limit bound stack rs = .ok out) :
    out.size ≤ cap := by
  rw [scan.eq_def] at ok
  split at ok
  next here =>
    cases parsed : readHeader input pos limit here bound stack.isEmpty with
    | error e => simp [parsed] at ok
    | ok head =>
      simp only [parsed] at ok
      split at ok <;> try contradiction
      split at ok
      · exact scan_fits (by simp; omega) ok
      · exact scan_fits (by simp; omega) ok
  next =>
    cases stack with
    | nil => cases ok; exact space
    | cons frame rest => exact scan_fits (by simpa using space) ok
termination_by (input.size-pos,stack.length)
decreasing_by
  all_goals try (apply Prod.Lex.right; simp_all)
  all_goals try (apply Prod.Lex.left; have := head.listProgress (by assumption); have := head.inside; omega)
  all_goals try (apply Prod.Lex.left; have := head.progress; have := head.inside; omega)

theorem decode_records_fit {input : ByteArray} {cap : Nat} {out : Array Record}
    (ok : rlp_decode input cap = .ok out) : 24 + 32*out.size ≤ cap := by
  have nonempty := (DecoderRecords.result ok).1.nonempty
  unfold rlp_decode at ok
  split at ok <;> try contradiction
  have fit := scan_fits (by simp) ok
  unfold recordsThatFit at fit
  omega

end Rlp.Reference
