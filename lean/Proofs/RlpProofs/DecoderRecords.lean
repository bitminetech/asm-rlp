import RlpProofs.Decoder
import RlpProofs.DecodedForest

namespace Rlp.Reference
open EthLib.Serialization.Rlp

namespace DecoderRecords

private abbrev Parent (n : Nat) := Frame n × List Item
private def frames (ps : List (Parent n)) := ps.map Prod.fst
private def upstream (ps : List (Parent n)) : List (OpenList n) :=
  ps.map fun (f,done) => ⟨f.stop, f.bound, done⟩
private def outer (stop : Nat) (ps : List (Parent n)) := ps.foldl (fun _ p => p.1.stop) stop

/-- Every ancestor remembers its unfinished record and the completed siblings
preceding it. The sentinel is the unique top-level list at index zero. -/
private inductive Ancestors (input : ByteArray) (rs : Array Record) :
    List (Parent input.size) → Nat → Prop where
  | root {off len} (record : rs[0]? = some ⟨.list,off,len,1⟩) (within : off+len ≤ input.size) :
      Ancestors input rs [] 1
  | more {first parents i off len items limit bound} (rest : Ancestors input rs parents first)
      (siblings : DecodedForest input rs first i items)
      (record : rs[i]? = some ⟨.list,off,len,1⟩) (within : off+len ≤ input.size) :
      Ancestors input rs ((⟨i,limit,bound⟩,items)::parents) (i+1)

private theorem Ancestors.transport {rs table : Array Record} (anc : Ancestors input rs parents first)
    (same : ∀ j, j < first → table[j]? = rs[j]?) : Ancestors input table parents first := by
  induction anc with
  | root record within => exact .root ((same 0 (by decide)).trans record) within
  | more rest siblings record within ih =>
    have ordered := siblings.ordered
    exact .more (ih fun j h => same j (by omega))
      (siblings.transport fun j _ h => same j (by omega)) ((same _ (by omega)).trans record) within

private def close (rs : Array Record) (i : Nat) :=
  rs.modify i fun r => {r with items := rs.size-i}

private theorem close_keeps {i j} (h : i ≠ j) (rs : Array Record) : (close rs i)[j]? = rs[j]? := by
  simp [close, Array.getElem?_modify, h]

private theorem close_record {rs : Array Record} {i off len}
    (head : rs[i]? = some ⟨.list,off,len,1⟩) :
    (close rs i)[i]? = some ⟨.list,off,len,rs.size-i⟩ := by
  simp [close, Array.getElem?_modify, head]

private theorem push_keeps (rs : Array Record) (r : Record) {j} (h : j < rs.size) :
    (rs.push r)[j]? = rs[j]? := by simp [Array.getElem?_push, Nat.ne_of_lt h]

private theorem scan_inner (input : ByteArray) (cap pos limit : Nat) (bound : limit ≤ input.size)
    (ps : List (Parent input.size)) (first : Nat) (done : List Item) (rs result : Array Record)
    (anc : Ancestors input rs ps first) (forest : DecodedForest input rs first rs.size done)
    (top : input.size = outer limit ps)
    (ok : scan input cap pos limit bound (frames ps ++ [⟨0,input.size,Nat.le_refl _⟩]) rs = .ok result) :
    ∃ items, decodeItemsLoop input pos ⟨limit,bound,done⟩ (upstream ps) = .ok items ∧
      DecodedForest input result 0 result.size [.list items] ∧ (recordAt result 0).items = result.size ∧
      0 < result.size := by
  rw [scan.eq_def] at ok
  rw [decodeItemsLoop.eq_def]
  by_cases here : pos < limit
  · simp only [dif_pos here] at ok ⊢
    have nested : (frames ps ++ [Frame.mk 0 input.size (Nat.le_refl _)]).isEmpty = false := by simp
    rw [nested] at ok
    cases parsed : readHeader input pos limit here bound false with
    | error e => simp [parsed] at ok
    | ok head =>
      simp only [parsed] at ok
      split at ok <;> try contradiction
      have checked := readHeader_sound parsed
      rcases head with ⟨kind,start,len,progress,fits,advance⟩
      let r : Record := ⟨kind,start,len,1⟩
      have a := anc.transport (table := rs.push r) (fun j lo => push_keeps rs r (Nat.lt_of_lt_of_le lo forest.ordered))
      have f := forest.transport (table := rs.push r) (fun j _ hi => push_keeps rs r hi)
      have headAt : (rs.push r)[rs.size]? = some r := by simp
      cases kind with
      | bytes =>
        simp [Head.upstream] at checked
        rw [checked]
        exact scan_inner input cap (start+len) limit bound ps first _ _ result a
          (by simpa using f.bytes headAt (Nat.le_trans fits bound)) top ok
      | list =>
        simp [Head.upstream] at checked
        rw [checked]
        let frame : Frame input.size := ⟨rs.size,limit,bound⟩
        exact scan_inner input cap start (start+len) (Nat.le_trans fits bound) ((frame,done)::ps)
          (rs.size+1) [] (rs.push r) result (.more a f headAt (Nat.le_trans fits bound))
          (by simp; exact .empty _) top ok
  · simp only [dif_neg here] at ok ⊢
    generalize parentEq : ps = original at anc
    cases anc with
    | root head inside =>
      rw [parentEq] at top ok
      change input.size = limit at top
      change scan input cap pos input.size _ [] (close rs 0) = .ok result at ok
      rw [scan.eq_def, dif_neg (by omega)] at ok
      cases ok
      have fixed := close_record head
      have children := forest.transport (table := close rs 0) (fun j lo _ => close_keeps (by omega) rs)
      refine ⟨done.reverse,rfl,?_,?_,?_⟩
      · simpa [close] using DecodedForest.list (.empty 0) fixed inside children
      · simp [recordAt, close, Array.getElem?_modify, head]
      · simpa [close] using forest.ordered
    | @more parentFirst rest i off len items parentLimit parentBound prior siblings head within =>
      rw [parentEq] at top ok
      let updated := close rs i
      have ord := siblings.ordered
      have earlier := prior.transport (table := updated) (fun j lo => close_keeps (by omega) rs)
      have before := siblings.transport (table := updated) (fun j _ hi => close_keeps (by omega) rs)
      have children := forest.transport (table := updated) (fun j lo _ => close_keeps (by omega) rs)
      have complete := DecodedForest.list before (close_record head) within children
      exact scan_inner input cap pos parentLimit parentBound rest parentFirst _ updated result earlier
        (by simpa [updated,close] using complete) top ok
termination_by (input.size-pos, ps.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp [parentEq]
    | apply Prod.Lex.left; have := advance rfl; omega
    | apply Prod.Lex.left; omega

private theorem singleton_table {rs : Array Record} {input : ByteArray} {v : Item}
    (forest : DecodedForest input rs 0 rs.size [v]) (root : (recordAt rs 0).items = rs.size)
    (nonempty : 0 < rs.size) : WellFormed rs input ∧ itemAt rs input 0 = v := by
  refine ⟨⟨nonempty,root,fun i inside => forest.fields i (Nat.zero_le _) inside⟩,?_⟩
  have interpreted := forest.values
  rw [childIndices, if_pos nonempty, root, Nat.max_eq_right nonempty, Nat.zero_add,
    childIndices, if_neg (Nat.lt_irrefl _)] at interpreted
  simpa using interpreted

/-- Successful ABI decoding always yields a well-formed preorder table whose
interpretation is exactly the item returned by the pinned strict decoder. -/
theorem result {input : ByteArray} {capacity : Nat} {rs : Array Record}
    (ok : rlp_decode input capacity = .ok rs) :
    WellFormed rs input ∧ decode input = .ok (itemAt rs input 0) := by
  unfold rlp_decode at ok
  split at ok <;> try contradiction
  next nonempty =>
    have here : 0 < input.size := by omega
    rw [scan.eq_def, dif_pos here] at ok
    cases parsed : readHeader input 0 input.size here (Nat.le_refl _) true with
    | error e => simp [parsed] at ok
    | ok head =>
      simp only [List.isEmpty_nil, parsed] at ok
      split at ok <;> try contradiction
      have checked := readHeader_sound parsed
      have finish := readHeader_root_end parsed
      rcases head with ⟨kind,start,len,progress,fits,advance⟩
      change start+len = input.size at finish
      cases kind with
      | bytes =>
        change scan input _ (start+len) input.size _ [] _ = .ok rs at ok
        rw [scan.eq_def, dif_neg (by omega)] at ok
        cases ok
        let record : Record := ⟨.bytes,start,len,1⟩
        have leaf : (#[record] : Array Record)[0]? = some record := rfl
        have f := DecodedForest.bytes (.empty 0) leaf fits
        obtain ⟨wf, decoded⟩ := singleton_table f (by rfl) (by simp)
        refine ⟨wf, ?_⟩
        simp only [Head.upstream] at checked
        change decode input = .ok (itemAt #[record] input 0)
        rw [decoded]
        simp [decode, decodeItem, checked, finish, bind, Except.bind]
      | list =>
        let record : Record := ⟨.list,start,len,1⟩
        have root : Ancestors input #[record] [] 1 := .root (by rfl) fits
        obtain ⟨items, parsedItems, forest, span, count⟩ := scan_inner input (recordsThatFit capacity)
          start (start+len) fits [] 1 [] #[record] rs root (.empty _) finish.symm ok
        change decodeItems input start (start+len) fits = .ok items at parsedItems
        obtain ⟨wf, decoded⟩ := singleton_table forest span count
        refine ⟨wf, ?_⟩
        simp only [Head.upstream] at checked
        rw [decoded]
        simp only [decode, decodeItem, checked, parsedItems, bind, Except.bind]
        simp [finish]

end DecoderRecords
end Rlp.Reference
