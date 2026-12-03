import RlpReference.Decode

namespace Rlp.Reference
open EthLib.Serialization.Rlp

/-- Successful parsing must identify precisely the same payload span as the
strict upstream decoder, including the unprefixed one-byte encoding. -/
def Head.upstream (head : Head pos limit) (input : ByteArray) : ItemHead pos limit :=
  match hk : head.kind with
  | .bytes => .bytes (input.extract head.start (head.start+head.length))
      (head.start+head.length) head.progress head.inside
  | .list => .list head.start (head.start+head.length) (head.listProgress hk) (by omega) head.inside

private def Kind.asPayload : Kind → PayloadKind
  | .bytes => .bytes
  | .list => .list

private theorem upstream_short (input : ByteArray) (first : UInt8) (pos stop : Nat)
    (bound : stop ≤ input.size) (short : prefixTag first ≤ 55) :
    readPrefix input first pos stop bound = .ok ((prefixKind first).asPayload, 0, prefixTag first) := by
  by_cases bytes : first < 0xc0
  · have h : first < 0xb8 := by
      simp [prefixTag, bytes] at short
      change first.toNat < 184
      omega
    simp [readPrefix, h, prefixKind, prefixTag, bytes, Kind.asPayload]
  · have h : first < 0xf8 := by
      simp [prefixTag, bytes] at short
      change first.toNat < 248
      omega
    have h2 : ¬first < 0xb8 := by
      change ¬first.toNat < 184
      change ¬first.toNat < 192 at bytes
      omega
    simp [readPrefix, h, h2, bytes, prefixKind, prefixTag, Kind.asPayload]

private theorem upstream_long (input : ByteArray) (first : UInt8) (pos stop : Nat)
    (bound : stop ≤ input.size) (long : 55 < prefixTag first)
    (headFits : pos + (prefixTag first - 55) ≤ stop)
    (nonzero : input[pos]'(by omega) ≠ 0)
    (canonical : 56 ≤ readBigEndian input pos (prefixTag first-55) 0 (by omega)) :
    readPrefix input first pos stop bound = .ok ((prefixKind first).asPayload, prefixTag first-55,
      readBigEndian input pos (prefixTag first-55) 0 (by omega)) := by
  have notShort : ¬ first < 0xb8 := by
    unfold prefixTag at long
    split at long <;> change ¬ first.toNat < 184 <;> omega
  by_cases bytes : first < 0xc0
  · have width : first.toNat - 0xb7 = prefixTag first - 55 := by simp [prefixTag, bytes]; omega
    simp only [readPrefix, if_neg notShort, if_pos bytes, readPrefix.readLongLength, width]
    simp [prefixKind, bytes, Kind.asPayload, show ¬stop-pos < prefixTag first-55 by omega,
      show prefixTag first-55 ≠ 0 by omega, nonzero, show ¬ _ < 56 from Nat.not_lt.mpr canonical]
  · have listLong : ¬first < 0xf8 := by
      simp [prefixTag, bytes] at long
      change ¬ first.toNat < 248
      omega
    have width : first.toNat - 0xf7 = prefixTag first - 55 := by simp [prefixTag, bytes]; omega
    simp only [readPrefix, if_neg notShort, if_neg bytes, if_neg listLong, readPrefix.readLongLength, width]
    simp [prefixKind, bytes, Kind.asPayload, show ¬stop-pos < prefixTag first-55 by omega,
      show prefixTag first-55 ≠ 0 by omega, nonzero, show ¬ _ < 56 from Nat.not_lt.mpr canonical]

private theorem finish_facts {input pos limit width len bound kind root head}
    (accepted : finishHeader input pos limit width len bound kind root = .ok head) :
    head.kind = kind ∧ head.start = pos+1+width ∧ head.length = len ∧
      (width > 0 → 56 ≤ len) ∧
      (kind = .bytes → len = 1 → ∀ hi : pos+1+width < input.size, 0x80 ≤ input[pos+1+width]) := by
  unfold finishHeader at accepted
  dsimp only at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  next canon =>
    split at accepted
    · split at accepted <;> try contradiction
      cases accepted
      simp_all
    · cases accepted
      simp_all

private theorem upstream_finished {input pos limit width len bound kind root head}
    (here : pos < limit) (prefixed : ¬ input[pos]'(by omega) < 0x80)
    (parsed : readPrefix input (input[pos]'(by omega)) (pos+1) limit bound = .ok (kind.asPayload, width, len))
    (accepted : finishHeader input pos limit width len bound kind root = .ok head) :
    readHead input pos limit bound = .ok (head.upstream input) := by
  obtain ⟨hk, start, length, _, canonical⟩ := finish_facts accepted
  have fits := head.inside
  rw [start, length] at fits
  simp only [readHead, dif_pos here, if_neg prefixed, parsed, bind, Except.bind, dif_pos fits]
  cases kind with
  | bytes =>
    have noLow : ¬ (len = 1 ∧ ∃ inside : pos+1+width < input.size, input[pos+1+width] < 0x80) := by
      rintro ⟨one, idx, low⟩
      exact (Nat.not_lt_of_le (canonical rfl one idx)) low
    simp [Kind.asPayload, Head.upstream, start, length, noLow]
    split <;> simp_all
  | list =>
    simp [Kind.asPayload, Head.upstream, start, length]
    split <;> simp_all

theorem readHeader_sound {input : ByteArray} {pos limit : Nat} {here : pos < limit}
    {bound : limit ≤ input.size} {root : Bool} {head : Head pos limit}
    (accepted : readHeader input pos limit here bound root = .ok head) :
    readHead input pos limit bound = .ok (head.upstream input) := by
  let first := input[pos]'(by omega)
  unfold readHeader at accepted
  dsimp only at accepted
  by_cases low : first < 0x80
  · rw [if_pos low] at accepted
    split at accepted <;> try contradiction
    cases accepted
    dsimp [first] at low
    simp only [readHead, dif_pos here, if_pos low, Head.upstream]
    simp [ByteArray.extract_add_one (a := input) (i := pos) (by omega)]
    rfl
  · rw [if_neg low] at accepted
    split at accepted <;> try contradiction
    next headerFits =>
      split at accepted
      next short =>
        change prefixTag first - 55 = 0 at short
        apply upstream_finished here low _ accepted
        rw [show prefixTag input[pos] - 55 = 0 from short]
        exact upstream_short input first (pos+1) limit bound (by omega)
      next nonzeroWidth =>
        change prefixTag first - 55 ≠ 0 at nonzeroWidth
        split at accepted <;> try contradiction
        next nonzero =>
          split at accepted <;> try contradiction
          exact upstream_finished here low (upstream_long input first (pos+1) limit bound
            (by omega) headerFits nonzero ((finish_facts accepted).2.2.2.1 (Nat.pos_of_ne_zero nonzeroWidth))) accepted

private theorem finish_root_end {input pos limit width len bound kind head}
    (accepted : finishHeader input pos limit width len bound kind true = .ok head) :
    head.start + head.length = limit := by
  obtain ⟨_, start, length, _⟩ := finish_facts accepted
  rw [start, length]
  unfold finishHeader at accepted
  dsimp only at accepted
  split at accepted <;> try contradiction
  split at accepted <;> simp_all

theorem readHeader_root_end {input pos limit here bound head}
    (accepted : readHeader input pos limit here bound true = .ok head) :
    head.start + head.length = limit := by
  unfold readHeader at accepted
  dsimp only at accepted
  split at accepted
  · split at accepted <;> try contradiction
    cases accepted
    simp_all
  · split at accepted <;> try contradiction
    split at accepted
    · exact finish_root_end accepted
    · split at accepted <;> try contradiction
      split at accepted <;> try contradiction
      exact finish_root_end accepted

private abbrev Parent (n : Nat) := Frame n × List Item
private def outerLists (xs : List (Parent n)) : List (OpenList n) :=
  xs.map fun (f, items) => ⟨f.stop, f.bound, items⟩

/-- An open-list traversal accepted by the ABI scanner is also accepted by
the upstream decoder at the same cursor and enclosing payload limits. -/
private theorem scan_inner_accepts (input : ByteArray) (cap pos limit : Nat) (bound : limit ≤ input.size)
    (root : Frame input.size) (parents : List (Parent input.size)) (done : List Item)
    (records result : Array Record)
    (ok : scan input cap pos limit bound (parents.map Prod.fst ++ [root]) records = .ok result) :
    ∃ xs, decodeItemsLoop input pos ⟨limit, bound, done⟩ (outerLists parents) = .ok xs := by
  rw [scan.eq_def] at ok
  rw [decodeItemsLoop.eq_def]
  by_cases here : pos < limit
  · simp only [dif_pos here] at ok ⊢
    cases parsed : readHeader input pos limit here bound (parents.map Prod.fst ++ [root]).isEmpty with
    | error e => simp [parsed] at ok
    | ok head =>
      simp only [parsed] at ok
      split at ok <;> try contradiction
      have checked := readHeader_sound parsed
      rcases head with ⟨kind, start, len, progress, fits, listProgress⟩
      cases kind with
      | bytes =>
        simp [Head.upstream] at checked
        simp only [checked]
        exact scan_inner_accepts input cap _ limit bound root parents
          (.bytes (input.extract start (start+len)) :: done) _ result ok
      | list =>
        simp [Head.upstream] at checked
        simp only [checked]
        let frame : Frame input.size := ⟨records.size, limit, bound⟩
        exact scan_inner_accepts input cap start (start+len) (Nat.le_trans fits bound)
          root ((frame,done)::parents) [] _ result ok
  · simp only [dif_neg here] at ok ⊢
    cases hp : parents with
    | nil => exact ⟨done.reverse, rfl⟩
    | cons parent rest =>
      obtain ⟨frame, items⟩ := parent
      rw [hp] at ok
      exact scan_inner_accepts input cap pos frame.stop frame.bound root rest
        (.list done.reverse :: items) _ result ok
termination_by (input.size - pos, parents.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp [hp]
    | apply Prod.Lex.left; have := listProgress rfl; omega
    | apply Prod.Lex.left; omega

/-- Every wire input accepted by the ABI is accepted by the pinned strict RLP
decoder. This includes all capacities at which the ABI scanner succeeds. -/
theorem decode_accepted {input : ByteArray} {capacity : Nat} {records : Array Record}
    (ok : rlp_decode input capacity = .ok records) : ∃ value, decode input = .ok value := by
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
      have endPos := readHeader_root_end parsed
      rcases head with ⟨kind, start, len, progress, bound, listProgress⟩
      cases kind with
      | bytes =>
        simp [Head.upstream] at checked
        refine ⟨.bytes (input.extract start (start+len)), ?_⟩
        simp [decode, decodeItem, checked, show start+len = input.size from endPos,
          bind, Except.bind]
      | list =>
        simp [Head.upstream] at checked
        let root : Frame input.size := ⟨0,input.size,Nat.le_refl _⟩
        obtain ⟨contents, decoded⟩ := scan_inner_accepts input (recordsThatFit capacity)
          start (start+len) bound root [] [] _ records ok
        refine ⟨.list contents, ?_⟩
        change decodeItems input start (start+len) bound = .ok contents at decoded
        simp only [decode, decodeItem, checked, decoded, bind, Except.bind]
        simp [show start+len = input.size from endPos]

end Rlp.Reference
