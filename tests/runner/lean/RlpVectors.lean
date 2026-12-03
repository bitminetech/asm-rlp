import RlpReference

open Rlp.Reference

private structure Cursor where
  bytes : ByteArray
  pos : Nat

private abbrev Reader := StateT Cursor (Except String)

private def takeBytes (n : Nat) : Reader ByteArray := do
  let c ← get
  if c.pos + n > c.bytes.size then throw s!"truncated vector file at {c.pos}"
  set { c with pos := c.pos + n }
  return c.bytes.extract c.pos (c.pos + n)

private def word : Reader Nat := do
  return (← takeBytes 8).toList.foldr (fun b acc => acc * 256 + b.toNat) 0

private def blob : Reader ByteArray := do takeBytes (← word)

private def valid (input : ByteArray) : Reader Unit := do
  let n ← word
  let mut expected := #[]
  let mut sizes := #[]
  for _ in [:n] do
    let tag ← word
    let kind ← match tag with
      | 1 => pure Kind.bytes
      | 2 => pure Kind.list
      | _ => throw "bad record tag"
    let r : Record := ⟨kind, ← word, ← word, ← word⟩
    expected := expected.push r
    -- The oracle supplies each *payload* span, including the encoded children of lists.
    let len := if kind == .bytes && r.length = 1 && input[r.offset]! < 128 then 1
               else prefixSize r.length + r.length
    sizes := sizes.push len
  let cap := 24 + 32*n
  let scr := scratchSize n
  match rlp_decode input cap with
  | .ok actual => unless actual == expected do throw "decode records"
  | .error e => throw s!"decode status {e.code}"
  match rlp_decode input (cap-1) with
  | .error .bufferTooSmall => pure ()
  | _ => throw "decode with short output"
  match rlp_measure expected input scr with
  | .ok actual => unless sizes == actual do throw "subtree lengths"
  | .error e => throw s!"measure status {e.code}"
  match rlp_measure expected input (scr-1) with
  | .error .bufferTooSmall => pure ()
  | _ => throw "measure with short scratch"
  let capacity := 24 + input.size
  match rlp_encode_size expected input scr with
  | .ok size => unless size == capacity do throw "encoded size"
  | .error e => throw s!"encode_size status {e.code}"
  match rlp_encode expected input scr capacity with
  | .ok actual => unless actual == input do throw "encode bytes"
  | .error e => throw s!"encode status {e.code}"
  match rlp_encode expected input scr (capacity-1) with
  | .error .bufferTooSmall => pure ()
  | _ => throw "encode with short output"
  match EthLib.Serialization.Rlp.decode input with
  | .ok raw =>
    match EthLib.Serialization.Rlp.encode raw with
    | .ok bytes => unless bytes == input do throw "EthLib round trip"
    | .error _ => throw "EthLib could not re-encode its decoded value"
  | .error _ => throw "EthLib rejected a valid case"

private def rejected (input : ByteArray) : Reader Unit := do
  let status ← word
  match rlp_decode input (24 + 32*input.size) with
  | .error e => unless e.code == status do throw s!"expected status {status}, got {e.code}"
  | .ok _ => throw "accepted a refusal"
  match EthLib.Serialization.Rlp.decode input with
  | .error _ => pure ()
  | .ok _ => throw "EthLib accepted a refusal"

private def checkFile (expectedKind : Nat) : Reader Nat := do
  unless (← takeBytes 8) == "RLPVEC01".toUTF8 do throw "wrong vector file magic"
  unless (← word) == expectedKind do throw "wrong vector file kind"
  let count ← word
  if count = 0 then throw "empty vector file"
  for _ in [:count] do
    let name := String.fromUTF8! (← blob)
    let input ← blob
    try
      if expectedKind = 1 then valid input else rejected input
    catch e => throw s!"{name}: {e}"
  let c ← get
  unless c.pos = c.bytes.size do throw "trailing vector data"
  return count

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: rlp-reference-vectors VECTOR_DIR")
  for (name, kind) in [("rlptests-valid",1), ("rlptests-reject",2),
                        ("generated-valid",1), ("generated-reject",2)] do
    let file := System.FilePath.mk dir / (name ++ ".bin")
    let data ← IO.FS.readBinFile file
    match (checkFile kind).run ⟨data, 0⟩ with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok (n, _) => IO.println s!"{name}: {n} passed"
