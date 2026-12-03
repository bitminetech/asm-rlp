import RlpProofs.ARM64.DecodeRecordMemory
import RlpProofs.DecoderOuter
import RlpProofs.RecordTable

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout

def linkedRecord {pos stop} (head : Head pos stop) (fs : List (Frame n)) : Record :=
  ⟨head.kind,head.start,head.length,if head.kind = .bytes then 1 else parentLink fs⟩

/-- The only changes to decoder memory are publishing a complete record,
closing its subtree, and publishing the two result header words. -/
inductive DecodeWrite where
  | record (index : Nat) (row : Record)
  | close (index count : Nat)
  | publish (count : Nat)

def DecodeWrite.apply (base : Addr) (m : Arm64.Memory) : DecodeWrite → Arm64.Memory
  | .record i r => storeRecord m base (slotOffset i) r
  | .close i n => putWord m base (slotOffset i+24) (n-i)
  | .publish n => putWord (putWord m base 8 24) base 16 n

def applyDecodeWrites (base : Addr) (m : Arm64.Memory) (writes : List DecodeWrite) : Arm64.Memory :=
  writes.foldl (DecodeWrite.apply base) m

/-- Public input fixes the sequence of stores, including those before a
refusal. List links are replaced exactly when the parser closes each list. -/
def scanWrites (input : ByteArray) (cap pos stop : Nat) (bound : stop ≤ input.size)
    (frames : List (Frame input.size)) (count : Nat) : List DecodeWrite :=
  if here : pos < stop then
    match readHeader input pos stop here bound frames.isEmpty with
    | .error _ => []
    | .ok head =>
      if count ≥ cap then []
      else
        let write := DecodeWrite.record count (linkedRecord head frames)
        match hk : head.kind with
        | .bytes => write :: scanWrites input cap (head.start+head.length) stop bound frames (count+1)
        | .list => write :: scanWrites input cap head.start (head.start+head.length)
            (head.inside.trans bound) (⟨count,stop,bound⟩::frames) (count+1)
  else match frames with
       | [] => [.publish count]
       | f::rest => .close f.index count :: scanWrites input cap pos f.stop f.bound rest count
termination_by (input.size-pos,frames.length)
decreasing_by
  · apply Prod.Lex.left; have := head.progress; have := head.inside; omega
  · apply Prod.Lex.left; have := head.listProgress hk; have := head.inside; omega
  · apply Prod.Lex.right; simp

private theorem sameByte_write8 {m n : Arm64.Memory} {a : Addr}
    (same : m.read8 a = n.read8 a) (dest : Addr) (v : BitVec 8) :
    (m.write8 dest v).read8 a = (n.write8 dest v).read8 a := by
  by_cases hit : a = dest
  · simp [Arm64.Memory.write8,Arm64.Memory.read8,hit]
  · simpa only [Arm64.Memory.write8,Arm64.Memory.read8,if_neg hit] using same

private theorem sameByte_word {m n : Arm64.Memory} {a : Addr}
    (same : m.read8 a = n.read8 a) (base : Addr) (off val : Nat) :
    (putWord m base off val).read8 a = (putWord n base off val).read8 a := by
  unfold putWord Arm64.Memory.write64
  repeat' apply sameByte_write8
  exact same

theorem applyDecodeWrites_sameByte (base : Addr) (ws : List DecodeWrite) {m n : Arm64.Memory} {addr : Addr}
    (same : m.read8 addr = n.read8 addr) :
    (applyDecodeWrites base m ws).read8 addr = (applyDecodeWrites base n ws).read8 addr := by
  induction ws generalizing m n with
  | nil => exact same
  | cons op rest ih =>
    apply ih
    cases op <;> dsimp only [DecodeWrite.apply,storeRecord]
    all_goals repeat' apply sameByte_word
    all_goals exact same

end Rlp.ARM64
