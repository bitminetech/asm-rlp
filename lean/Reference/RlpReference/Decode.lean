import RlpReference.Types

namespace Rlp.Reference

inductive HeaderError where
  | truncated | negativeLength | trailingBytes | nonCanonical

def HeaderError.status : HeaderError → Status
  | .truncated => .truncated
  | .negativeLength => .negativeLength
  | .trailingBytes => .trailingBytes
  | .nonCanonical => .nonCanonical

structure Head (pos limit : Nat) where
  kind : Kind
  start : Nat
  length : Nat
  progress : pos < start + length
  inside : start + length ≤ limit
  listProgress : kind = .list → pos < start

def prefixKind (first : UInt8) : Kind := if first < 0xc0 then .bytes else .list

def prefixTag (first : UInt8) : Nat :=
  if first < 0xc0 then first.toNat - 128 else first.toNat - 192

/-- The nested long form checks the enclosing extent before rejecting a short
payload in long form. At the root that canonicality check already ran. -/
def finishHeader (input : ByteArray) (pos limit width len : Nat) (bound : limit ≤ input.size)
    (kind : Kind) (root : Bool) : Except HeaderError (Head pos limit) :=
  let start := pos+1+width
  if fit : start + len ≤ limit then
    if root && start + len != limit then .error .trailingBytes
    else if width > 0 && len < 56 then .error .nonCanonical
    else if single : kind = .bytes ∧ len = 1 then
      if input[start]'(by omega) < 0x80 then .error .nonCanonical
      else .ok ⟨kind, start, len, by dsimp [start]; omega, fit, by dsimp [start]; omega⟩
    else .ok ⟨kind, start, len, by dsimp [start]; omega, fit, by dsimp [start]; omega⟩
  else .error .truncated

/-- At the root ethereum-rlp checks the declared total before descending.
Inside a list it first checks that the child fits the enclosing payload. -/
def readHeader (input : ByteArray) (pos limit : Nat) (h : pos < limit)
    (bound : limit ≤ input.size) (root : Bool) : Except HeaderError (Head pos limit) :=
  let first := input[pos]'(by omega)
  if first < 0x80 then
    if root && pos + 1 != limit then .error .negativeLength
    else .ok ⟨.bytes, pos, 1, by omega, by omega, by simp⟩
  else
    let kind := prefixKind first
    let tag := prefixTag first
    let width := tag - 55
    if hHead : pos + 1 + width ≤ limit then
      if hz : width = 0 then finishHeader input pos limit width tag bound kind root
      else if input[pos+1]'(by omega) = 0 then .error .nonCanonical
      else
        let len := EthLib.Serialization.Rlp.readBigEndian input (pos+1) width 0 (by omega)
        if root && len < 56 then .error .nonCanonical
        else finishHeader input pos limit width len bound kind root
    else .error .truncated

structure Frame (size : Nat) where
  index : Nat
  stop : Nat
  bound : stop ≤ size

/-- An open list records its own slot. Closing it fills in its subtree count. -/
def scan (input : ByteArray) (cap pos limit : Nat) (bound : limit ≤ input.size)
    (openLists : List (Frame input.size)) (records : Array Record) : Result (Array Record) :=
  if h : pos < limit then
    match readHeader input pos limit h bound openLists.isEmpty with
    | .error e => .error e.status
    | .ok head =>
      if records.size ≥ cap then .error .bufferTooSmall
      else
        let index := records.size
        let updated := records.push ⟨head.kind, head.start, head.length, 1⟩
        match _hk : head.kind with
        | .bytes => scan input cap (head.start + head.length) limit bound openLists updated
        | .list =>
          scan input cap head.start (head.start + head.length) (Nat.le_trans head.inside bound)
            (⟨index, limit, bound⟩ :: openLists) updated
  else match openLists with
    | [] => .ok records
    | frame :: rest =>
      let updated := records.modify frame.index fun r => { r with items := records.size - frame.index }
      scan input cap pos frame.stop frame.bound rest updated
termination_by (input.size - pos, openLists.length)
decreasing_by
  · apply Prod.Lex.left; have := head.progress; have := head.inside; omega
  · apply Prod.Lex.left; have := head.listProgress _hk; have := head.inside; omega
  · apply Prod.Lex.right; simp

def rlp_decode (input : ByteArray) (itemsSize : Nat) : Result (Array Record) :=
  if input.size = 0 then .error .empty
  else scan input (recordsThatFit itemsSize) 0 input.size (by omega) [] #[]

theorem scan_capacity (input : ByteArray) (cap pos limit : Nat) (bound : limit ≤ input.size)
    (stack : List (Frame input.size)) (rs : Array Record)
    (enough : input.size ≤ cap) (consumed : rs.size ≤ pos) :
    scan input cap pos limit bound stack rs ≠ .error .bufferTooSmall := by
  rw [scan.eq_def]
  split
  next here =>
    cases parsed : readHeader input pos limit here bound stack.isEmpty with
    | error e => cases e <;> simp [HeaderError.status]
    | ok head =>
      simp only [if_neg (show ¬rs.size ≥ cap by omega)]
      split
      next => exact scan_capacity _ _ _ _ _ _ _ enough (by simp; have := head.progress; omega)
      next hk => exact scan_capacity _ _ _ _ _ _ _ enough (by simp; have := head.listProgress hk; omega)
  next =>
    cases stack with
    | nil => simp
    | cons frame rest => exact scan_capacity _ _ _ _ _ _ _ enough (by simpa using consumed)
termination_by (input.size - pos, stack.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp
    | apply Prod.Lex.left; have := head.progress; have := head.inside; omega
    | apply Prod.Lex.left; have := head.listProgress (by assumption); have := head.inside; omega

theorem decode_sufficient (input : ByteArray) (capacity : Nat)
    (enough : 24 + 32 * input.size ≤ capacity) :
    rlp_decode input capacity ≠ .error .bufferTooSmall := by
  unfold rlp_decode
  split
  · simp
  · apply scan_capacity
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
      omega
    · simp

end Rlp.Reference
