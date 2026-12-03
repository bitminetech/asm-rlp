import EthLib.Serialization.Rlp.Decode

namespace Rlp.Reference

inductive Status where
  | ok | bufferTooSmall | empty | truncated | trailingBytes | negativeLength | nonCanonical
  | lengthOverflow
  deriving DecidableEq, Repr

def Status.code : Status → Nat
  | .ok => 0
  | .bufferTooSmall => 1
  | .empty => 2
  | .truncated => 3
  | .trailingBytes => 4
  | .negativeLength => 5
  | .nonCanonical => 6
  | .lengthOverflow => 7

inductive Kind where
  | bytes | list
  deriving BEq, DecidableEq, Repr, Inhabited

structure Record where
  kind : Kind
  offset : Nat
  length : Nat
  items : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

abbrev Result := Except Status

/-- Arbitrary-precision sizes. A failed conversion to a u64 is a distinct ABI failure. -/
def wordLimit : Nat := 2^64

def prefixSize (payload : Nat) : Nat :=
  if payload < 56 then 1 else 2 + payload.log2 / 8

def recordsThatFit (size : Nat) : Nat := (size - 24) / 32

def scratchSize (count : Nat) : Nat := 8 + 8 * count

end Rlp.Reference
