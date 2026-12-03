import RlpProofs.Decoder
import RlpProofs.DecoderStack

namespace Rlp.Reference

/-- The oldest list has the exact extent of the root encoding. Each inner
list lies within its parent. This justifies returning as soon as the root's
backlink is popped. -/
def NestedExtents (stop : Nat) : List (Frame n) → Prop
  | [] => True
  | f :: fs => stop ≤ f.stop ∧ (fs = [] → stop = f.stop) ∧ NestedExtents f.stop fs

theorem NestedExtents.push {input : ByteArray} {fs : List (Frame input.size)} {pos stop : Nat} {idx : Nat}
    (outer : NestedExtents stop fs) {here : pos < stop} {bound : stop ≤ input.size}
    {head : Head pos stop} (parsed : readHeader input pos stop here bound fs.isEmpty = .ok head) :
    NestedExtents (head.start+head.length) (⟨idx,stop,bound⟩::fs) := by
  refine ⟨head.inside,?_,outer⟩
  rintro rfl
  exact readHeader_root_end parsed

theorem NestedExtents.pop {fs : List (Frame n)} {f : Frame n} {stop : Nat}
    (outer : NestedExtents stop (f::fs)) :
    stop ≤ f.stop ∧ (fs = [] → stop = f.stop) ∧ NestedExtents f.stop fs := outer

theorem positive_slots_fit {n cap : Nat} (positive : 0 < n) (space : n ≤ recordsThatFit cap) :
    24+32*n ≤ cap := by
  unfold recordsThatFit at space
  omega

/-- One record's store cannot wrap and cannot overwrite the all-ones
empty-stack marker. No extra workspace capacity is assumed. -/
theorem stored_index_bound {n cap : Nat} (space : n ≤ recordsThatFit cap) (size : cap < wordLimit) :
    n < wordLimit-1 := by
  unfold recordsThatFit wordLimit at *
  omega

end Rlp.Reference
