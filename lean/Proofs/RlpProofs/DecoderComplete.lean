import RlpProofs.Decoder

namespace Rlp.Reference
open EthLib.Serialization.Rlp

def endPos : ItemHead pos limit → Nat
  | .bytes _ next .. | .list _ next .. => next

private def payloadKind : Kind → PayloadKind
  | .bytes => .bytes
  | .list => .list

private structure PrefixFacts (input : ByteArray) (first : UInt8) (pos stop : Nat)
    (kind : PayloadKind) (width len : Nat) : Prop where
  kindEq : payloadKind (prefixKind first) = kind
  widthEq : prefixTag first - 55 = width
  fits : pos + width ≤ stop
  short : width = 0 → len = prefixTag first
  long : width ≠ 0 → ∃ h : pos + width ≤ input.size,
    (∀ idx : pos < input.size, input[pos] ≠ 0) ∧
    len = readBigEndian input pos width 0 h ∧ 56 ≤ len

private theorem longPrefix_facts {input : ByteArray} {first : UInt8} {pos stop : Nat}
    {bound : stop ≤ input.size} {kind sourceKind : PayloadKind} {width len k : Nat}
    (agrees : payloadKind (prefixKind first) = sourceKind) (widthEq : prefixTag first-55 = k)
    (parsed : readPrefix.readLongLength input pos stop bound sourceKind k = .ok (kind,width,len)) :
    PrefixFacts input first pos stop kind width len := by
  unfold readPrefix.readLongLength at parsed
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  dsimp only at parsed
  split at parsed <;> try contradiction
  cases parsed
  exact ⟨agrees, widthEq, by omega, by omega, fun _ => ⟨by omega, by intros; assumption, rfl, by omega⟩⟩

private theorem prefixFacts {input : ByteArray} {first : UInt8} {pos stop : Nat}
    {bound : stop ≤ input.size} (inRange : pos ≤ stop) {kind width len}
    (parsed : readPrefix input first pos stop bound = .ok (kind,width,len)) :
    PrefixFacts input first pos stop kind width len := by
  unfold readPrefix at parsed
  split at parsed
  next shortBytes =>
    cases parsed
    have bytes : first < 0xc0 := by
      change first.toNat < 184 at shortBytes
      change first.toNat < 192; omega
    have tag := show prefixTag first = first.toNat-128 by simp [prefixTag, bytes]
    refine ⟨by simp [payloadKind, prefixKind, bytes], ?_, by omega, by simp [tag], by simp⟩
    change first.toNat < 184 at shortBytes
    omega
  next =>
    split at parsed
    next bytes =>
      exact longPrefix_facts (by simp [payloadKind, prefixKind, bytes])
        (by simp [prefixTag, bytes]; omega) parsed
    next noBytes =>
      split at parsed
      next shortList =>
        cases parsed
        have tag := show prefixTag first = first.toNat-192 by simp [prefixTag, noBytes]
        refine ⟨by simp [payloadKind, prefixKind, noBytes], ?_, by omega, by simp [tag], by simp⟩
        change first.toNat < 248 at shortList
        omega
      next =>
        exact longPrefix_facts (by simp [payloadKind, prefixKind, noBytes])
          (by simp [prefixTag, noBytes]; omega) parsed

private theorem finish_complete {input : ByteArray} {pos limit width len : Nat}
    {bound : limit ≤ input.size} {kind : Kind} {root : Bool}
    (fits : pos+1+width+len ≤ limit)
    (full : root = true → pos+1+width+len = limit)
    (long : width ≠ 0 → 56 ≤ len)
    (canonical : kind = .bytes → len = 1 →
      ∀ h : pos+1+width < input.size, 0x80 ≤ input[pos+1+width]) :
    ∃ head, finishHeader input pos limit width len bound kind root = .ok head := by
  unfold finishHeader
  dsimp only
  rw [dif_pos fits]
  have trailing : (root && pos+1+width+len != limit) = false := by cases root <;> simp_all
  have small : (decide (width > 0) && decide (len < 56)) = false := by simp; omega
  simp only [trailing, small, Bool.false_eq_true, if_false]
  split
  next checks =>
    split
    next low => exact False.elim ((Nat.not_lt_of_le (canonical checks.1 checks.2 (by omega))) low)
    next => exact ⟨_, rfl⟩
  next => exact ⟨_, rfl⟩

private theorem header_of_finish {input : ByteArray} {pos limit : Nat} {here : pos < limit}
    {bound : limit ≤ input.size} {root : Bool} {width len head}
    (high : ¬ input[pos]'(by omega) < 0x80)
    (facts : PrefixFacts input (input[pos]'(by omega)) (pos+1) limit
      (payloadKind (prefixKind (input[pos]'(by omega)))) width len)
    (finish : finishHeader input pos limit width len bound (prefixKind (input[pos]'(by omega))) root = .ok head) :
    readHeader input pos limit here bound root = .ok head := by
  have widthEq := facts.widthEq
  subst width
  unfold readHeader
  dsimp only
  rw [if_neg high, dif_pos facts.fits]
  split
  next z => simpa only [facts.short z] using finish
  next nz =>
    obtain ⟨inside, nonzero, lengthEq, canon⟩ := facts.long nz
    rw [if_neg (nonzero (by omega)), ← lengthEq]
    have never : (root && decide (len < 56)) = false := by cases root <;> simp_all
    simp [never, finish]

theorem readHeader_complete {input : ByteArray} {pos limit : Nat} {here : pos < limit}
    {bound : limit ≤ input.size} {root : Bool} {up : ItemHead pos limit}
    (accepted : readHead input pos limit bound = .ok up)
    (full : root = true → endPos up = limit) :
    ∃ head, readHeader input pos limit here bound root = .ok head ∧ head.upstream input = up := by
  suffices existsHead : ∃ head, readHeader input pos limit here bound root = .ok head by
    obtain ⟨head, parsed⟩ := existsHead
    exact ⟨head, parsed, Except.ok.inj ((readHeader_sound parsed).symm.trans accepted)⟩
  let first := input[pos]'(by omega)
  by_cases low : first < 0x80
  · have parsed := accepted
    dsimp [first] at low
    simp [readHead, here, low] at parsed
    subst up
    have guard : (root && pos+1 != limit) = false := by cases root <;> simp_all [endPos]
    simp [readHeader, low, guard]
  · have high : ¬ input[pos]'(by omega) < 0x80 := low
    simp only [readHead, dif_pos here, if_neg high] at accepted
    cases pre : readPrefix input input[pos] (pos+1) limit bound with
    | error e => simp [pre, bind, Except.bind] at accepted
    | ok descriptor =>
      obtain ⟨kind, width, len⟩ := descriptor
      have facts := prefixFacts (by omega : pos+1 ≤ limit) pre
      have kindEq := facts.kindEq
      subst kind
      simp only [pre, bind, Except.bind] at accepted
      split at accepted <;> try contradiction
      next fits =>
        suffices good : (root = true → pos+1+width+len = limit) ∧
            (prefixKind input[pos] = .bytes → len = 1 →
              ∀ h : pos+1+width < input.size, 0x80 ≤ input[pos+1+width]) by
          obtain ⟨head, ok⟩ := finish_complete (input := input) (bound := bound) fits good.1
            (fun nz => (facts.long nz).choose_spec.2.2) good.2
          exact ⟨head, header_of_finish high facts ok⟩
        cases hk : prefixKind input[pos] with
        | list =>
          simp [hk, payloadKind] at accepted
          subst up
          exact ⟨full, by simp⟩
        | bytes =>
          simp only [hk, payloadKind] at accepted
          split at accepted <;> try contradiction
          next noLow =>
            cases accepted
            refine ⟨full, ?_⟩
            intro _ one idx
            exact Nat.le_of_not_lt (fun lo => noLow ⟨one, idx, lo⟩)

private abbrev Parent (n : Nat) := Frame n × List Item
private def openParents (xs : List (Parent n)) : List (OpenList n) :=
  xs.map fun (f, done) => ⟨f.stop, f.bound, done⟩

private def outerEnd (limit : Nat) (parents : List (Parent n)) : Nat :=
  parents.foldl (fun _ fr => fr.1.stop) limit

private theorem inner_complete (input : ByteArray) (cap pos limit : Nat) (bound : limit ≤ input.size)
    (root : Frame input.size) (parents : List (Parent input.size)) (done decoded : List Item)
    (records : Array Record) (enough : input.size ≤ cap) (atCursor : records.size ≤ pos)
    (top : root.stop ≤ outerEnd limit parents)
    (accepted : decodeItemsLoop input pos ⟨limit,bound,done⟩ (openParents parents) = .ok decoded) :
    ∃ result, scan input cap pos limit bound (parents.map Prod.fst ++ [root]) records = .ok result := by
  rw [decodeItemsLoop.eq_def] at accepted
  rw [scan.eq_def]
  by_cases here : pos < limit
  · simp only [dif_pos here] at accepted ⊢
    cases interpreted : readHead input pos limit bound with
    | error e => simp [interpreted] at accepted
    | ok value =>
      obtain ⟨head, parsed, eq⟩ := readHeader_complete (root := false) (here := here) interpreted (by simp)
      have nested : (parents.map Prod.fst ++ [root]).isEmpty = false := by simp
      simp only [nested, parsed, if_neg (show ¬ records.size ≥ cap by omega)]
      rw [interpreted, ← eq] at accepted
      rcases head with ⟨kind,start,len,progress,within,advance⟩
      cases kind with
      | bytes =>
        exact inner_complete input cap (start+len) limit bound root parents
          (.bytes (input.extract start (start+len)) :: done) decoded _ enough (by simp; omega)
          top accepted
      | list =>
        let frame : Frame input.size := ⟨records.size, limit, bound⟩
        exact inner_complete input cap start (start+len) (Nat.le_trans within bound) root
          ((frame,done)::parents) [] decoded _ enough (by simp; have := advance rfl; omega) top accepted
  · simp only [dif_neg here] at accepted ⊢
    cases hp : parents with
    | nil =>
      rw [hp] at top
      change root.stop ≤ limit at top
      rw [List.map_nil, List.nil_append]
      simp only
      rw [scan.eq_def, dif_neg (by omega)]
      exact ⟨_,rfl⟩
    | cons parent rest =>
      obtain ⟨frame, items⟩ := parent
      rw [hp] at top accepted
      exact inner_complete input cap pos frame.stop frame.bound root rest
        (.list done.reverse :: items) decoded _ enough (by simpa using atCursor) top accepted
termination_by (input.size - pos, parents.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp [hp]
    | apply Prod.Lex.left; have := advance rfl; omega
    | apply Prod.Lex.left; omega

private theorem endPos_of_item {input : ByteArray} {pos limit : Nat} {bound : limit ≤ input.size}
    {up : ItemHead pos limit} {value next}
    (head : readHead input pos limit bound = .ok up)
    (parsed : decodeItem input pos limit bound = .ok (value, next)) : endPos up = next.val := by
  cases up with
  | bytes payload stop after within =>
    simp [decodeItem, head] at parsed
    exact congrArg Subtype.val parsed.2
  | list start stop after ordered within =>
    simp only [decodeItem, head] at parsed
    split at parsed <;> try contradiction
    cases parsed
    rfl

/-- With room for one record per input byte, the ABI scanner accepts every item
the pinned strict decoder accepts. This also covers empty lists and arbitrary nesting. -/
theorem decode_complete {input : ByteArray} {capacity : Nat} {value : Item}
    (valid : decode input = .ok value) (enough : 24 + 32 * input.size ≤ capacity) :
    ∃ records, rlp_decode input capacity = .ok records := by
  have room : input.size ≤ recordsThatFit capacity := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    omega
  cases item : decodeItem input 0 input.size with
  | error e => simp [decode, item, bind, Except.bind] at valid
  | ok pair =>
    obtain ⟨tree, next⟩ := pair
    have full : next.val = input.size := by
      by_cases same : next.val = input.size
      · exact same
      · simp [decode, item, same, bind, Except.bind] at valid
    have here : 0 < input.size := by have := next.property; omega
    cases h : readHead input 0 input.size with
    | error e => simp [decodeItem, h] at item
    | ok up =>
      obtain ⟨head, parsed, eq⟩ := readHeader_complete (here := here) (root := true) h
        (fun _ => (endPos_of_item h item).trans full)
      have ends := readHeader_root_end parsed
      rw [← eq] at h
      rw [rlp_decode, if_neg (Nat.ne_of_gt here), scan.eq_def, dif_pos here]
      simp only [List.isEmpty_nil, parsed, Array.size_empty, if_neg (show ¬ 0 ≥ recordsThatFit capacity by omega)]
      rcases head with ⟨kind,start,len,progress,bound,advance⟩
      change start+len = input.size at ends
      cases kind with
      | bytes =>
        change ∃ rs, scan input (recordsThatFit capacity) (start+len) input.size _ [] _ = .ok rs
        rw [scan.eq_def, dif_neg (by omega)]
        exact ⟨_,rfl⟩
      | list =>
        simp only [Head.upstream] at h
        simp only [decodeItem, h] at item
        cases children : decodeItems input start (start+len) bound with
        | error e => simp [children] at item
        | ok contents =>
          let root : Frame input.size := ⟨0,input.size,Nat.le_refl _⟩
          apply inner_complete input (recordsThatFit capacity) start (start+len) bound
            root [] [] contents _ room
          · simp; have := advance rfl; omega
          · change input.size ≤ start+len
            omega
          · exact children

theorem decode_acceptance_iff (input : ByteArray) (capacity : Nat)
    (enough : 24 + 32 * input.size ≤ capacity) :
    (∃ records, rlp_decode input capacity = .ok records) ↔ ∃ value, decode input = .ok value :=
  ⟨fun ⟨_, parsed⟩ => decode_accepted parsed, fun ⟨_, parsed⟩ => decode_complete parsed enough⟩

end Rlp.Reference
