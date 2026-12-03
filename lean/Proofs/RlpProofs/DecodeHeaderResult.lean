import RlpReference.Decode

namespace Rlp.Reference

/-- Common decoder exits and record fields, without the proof fields of Head. -/
inductive HeaderResult where
  | error (error : HeaderError)
  | item (kind : Kind) (start length : Nat)

def headerResult {pos limit} : Except HeaderError (Head pos limit) → HeaderResult
  | .error e => .error e
  | .ok h => .item h.kind h.start h.length

/-- The short paths compare payload length against the remaining extent
before deciding root trailing bytes and the one-byte canonicality rule. -/
theorem read_short_header (input : ByteArray) {pos limit : Nat} (here : pos < limit) (bound : limit ≤ input.size)
    (root : Bool) (k : Kind) (n : Nat)
    (prefixed : ¬input[pos]'(by omega) < 0x80) (kind : prefixKind input[pos] = k)
    (tag : prefixTag input[pos] = n) (small : n ≤ 55) :
    headerResult (readHeader input pos limit here bound root) =
      if limit-pos ≤ n then .error .truncated
      else if root = true ∧ n+1 < limit-pos then .error .trailingBytes
      else if k = .bytes ∧ n = 1 ∧ input[pos+1]! < 0x80 then .error .nonCanonical
      else .item k (pos+1) n := by
  have width : n-55 = 0 := by omega
  have prefixFits : pos+1+0 ≤ limit := by omega
  have parses : readHeader input pos limit here bound root = finishHeader input pos limit 0 n bound k root := by
    simp [readHeader,prefixed,tag,width,kind,show pos+1 ≤ limit by omega]
  rw [parses]
  unfold finishHeader
  simp only [Nat.add_zero]
  by_cases truncated : limit-pos ≤ n
  · rw [if_pos truncated,dif_neg (show ¬pos+1+n ≤ limit by omega)]
    rfl
  have fits : pos+1+n ≤ limit := by omega
  rw [if_neg truncated,dif_pos fits]
  by_cases trailing : root = true ∧ n+1 < limit-pos
  · have yes : (root && pos+1+n != limit) = true := by
      obtain ⟨h,extent⟩ := trailing
      simp [h,show pos+1+n ≠ limit by omega]
    rw [if_pos trailing,if_pos yes]
    rfl
  rw [if_neg trailing]
  have no : (root && pos+1+n != limit) = false := by
    cases root <;> simp_all <;> omega
  simp only [no,Bool.false_eq_true,if_false,show ¬0 > 0 by decide,decide_false,Bool.false_and]
  by_cases singleton : k = .bytes ∧ n = 1
  · rw [dif_pos singleton]
    have inside : pos+1 < input.size := by have := singleton.2; omega
    simp only [getElem!_pos input (pos+1) inside,singleton.1,singleton.2,true_and]
    by_cases low : input[pos+1] < 0x80 <;> simp [low,headerResult]
  · rw [dif_neg singleton,if_neg (show ¬(k = .bytes ∧ n = 1 ∧ input[pos+1]! < 0x80) from
      fun h => singleton ⟨h.1,h.2.1⟩)]
    rfl

/-- Long-form prefix checks before reading its payload length. At the root,
a noncanonical long length has precedence over a truncated long payload. -/
theorem read_long_header (input : ByteArray) {pos limit : Nat} (here : pos < limit) (bound : limit ≤ input.size)
    (root : Bool) (k : Kind) (w : Nat) (positive : 0 < w) (prefixed : ¬input[pos]'(by omega) < 0x80)
    (kind : prefixKind input[pos] = k) (width : prefixTag input[pos]-55 = w) :
    headerResult (readHeader input pos limit here bound root) =
      if fit : pos+1+w ≤ limit then
        let len := EthLib.Serialization.Rlp.readBigEndian input (pos+1) w 0 (by omega)
        if input[pos+1]'(by omega) = 0 then .error .nonCanonical
        else if root = true ∧ len < 56 then .error .nonCanonical
        else if limit-pos-1-w < len then .error .truncated
        else if root = true ∧ len < limit-pos-1-w then .error .trailingBytes
        else if len < 56 then .error .nonCanonical
        else .item k (pos+1+w) len
      else .error .truncated := by
  simp only [readHeader,prefixed,if_false,width,kind]
  split
  next room =>
    simp only [dif_pos room,dif_neg (show w ≠ 0 by omega)]
    split
    next => rfl
    next nonzero =>
      let len := EthLib.Serialization.Rlp.readBigEndian input (pos+1) w 0 (by omega)
      by_cases shortRoot : root = true ∧ len < 56
      · have yes : (root && decide (len < 56)) = true := by simp [shortRoot.1,shortRoot.2]
        rw [if_pos shortRoot,if_pos yes]; rfl
      rw [if_neg shortRoot,if_neg (show ¬ (root && decide (len < 56)) = true by simpa using shortRoot)]
      unfold finishHeader
      change headerResult (if h : pos+1+w+len ≤ limit then _ else _) = _
      by_cases chopped : limit-pos-1-w < len
      · rw [dif_neg (show ¬pos+1+w+len ≤ limit by omega),if_pos chopped]; rfl
      rw [dif_pos (show pos+1+w+len ≤ limit by omega),if_neg chopped]
      by_cases trailing : root = true ∧ len < limit-pos-1-w
      · have yes : (root && pos+1+w+len != limit) = true := by simp [trailing.1,show pos+1+w+len ≠ limit by omega]
        rw [if_pos trailing,if_pos yes]; rfl
      have no : (root && pos+1+w+len != limit) = false := by cases root <;> simp_all <;> omega
      rw [if_neg trailing,if_neg (show ¬(root && pos+1+w+len != limit) = true by rw [no]; decide)]
      simp only [positive,decide_true,Bool.true_and,decide_eq_true_eq]
      by_cases small : len < 56
      · rw [if_pos small,if_pos small]; rfl
      rw [if_neg small,if_neg small,dif_neg (show ¬(k = .bytes ∧ len = 1) by omega)]
      rfl
  next missing => rfl

end Rlp.Reference
