import RlpProofs.ARM64.DecodeHeader
import RlpProofs.ARM64.DecodeEventAccess

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout
open Rlp.Baseline (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem literal_block {base sp read write root pos stop} :
    DecodeBlock base sp read write (literalEvents base sp root pos stop) := by
  unfold literalEvents literalGuardEvents
  apply DecodeBlock.append
  · cases root <;> apply DecodeBlock.straight <;> simp
  · split
    · exact DecodeBlock.empty _ _ _ _
    · apply DecodeBlock.straight; simp

private theorem classify_block {base sp read write tag} :
    DecodeBlock base sp read write (classifyEvents base sp tag) := by
  unfold classifyEvents
  apply DecodeBlock.append
  · apply DecodeBlock.straight; simp
  · split
    · exact DecodeBlock.empty _ _ _ _
    · apply DecodeBlock.append
      · apply DecodeBlock.straight; simp
      · split
        · exact DecodeBlock.empty _ _ _ _
        · apply DecodeBlock.straight; simp

private theorem singleton_block {base sp read write source one}
    (sampled : one = true → read source) :
    DecodeBlock base sp read write (singletonEvents base sp source one) := by
  cases one with
  | false => apply DecodeBlock.straight; simp
  | true =>
    apply DecodeBlock.append
    · apply DecodeBlock.append
      · apply DecodeBlock.straight; simp
      · apply DecodeBlock.load (by simp)
        simpa using sampled rfl
    · apply DecodeBlock.straight; simp

private theorem short_block {base sp source : Addr} {read write : Addr → Prop} {input : ByteArray}
    {pos stop n : Nat} (k : Kind) (root : Bool) (here : pos < stop) (bound : stop ≤ input.size)
    (wire : ∀ i, i < input.size → read (source+BitVec.ofNat 64 i)) :
    DecodeBlock base sp read write (shortHeaderEvents base sp source input pos stop k n root) := by
  have guardBlock : DecodeBlock base sp read write
      (shortGuardEvents (base+BitVec.ofNat 64 (shortEntry k)) sp root n (stop-pos)) := by
    unfold shortGuardEvents
    apply DecodeBlock.straight
    cases k <;> cases root <;> simp [shortEntry] <;> split <;> decide
  have body : DecodeBlock base sp read write (decodeStraight (base+BitVec.ofNat 64 (shortDataAt k)) sp
      (if k = .bytes then 3 else 2)) := by
    apply DecodeBlock.straight; cases k <;> simp [shortDataAt]
  unfold shortHeaderEvents
  dsimp only
  split
  · exact guardBlock
  next room =>
    split
    · exact guardBlock
    next =>
      cases k with
      | list => exact guardBlock.append body
      | bytes =>
        have sampled : (n == 1) = true → read (source+BitVec.ofNat 64 (pos+1)) := by
          intro eq
          have one : n = 1 := by simpa using eq
          exact wire _ (by omega)
        have checked := guardBlock.append (singleton_block (write := write) sampled)
        by_cases bad : n = 1 ∧ input[pos+1]! < 0x80
        · simpa only [if_pos bad] using checked
        · simpa only [if_neg bad] using checked.append body

private theorem long_guard_block {base sp read write addr width left}
    (sample : width < left → read addr) : DecodeBlock base sp read write (longGuardEvents base sp addr width left) := by
  unfold longGuardEvents
  split
  · apply DecodeBlock.straight; simp
  next ready =>
    apply DecodeBlock.append
    · apply DecodeBlock.straight; simp
    · apply DecodeBlock.cons
      · apply DecodeBlock.load (by simp)
        simpa using sample (by omega)
      · apply DecodeBlock.scalar; simp

private theorem length_block {base sp source inputSize read write} (pos width : Nat)
    (fit : pos+width ≤ inputSize) (wire : ∀ i, i < inputSize → read (source+BitVec.ofNat 64 i)) :
    DecodeBlock base sp read write (lengthEvents base sp source pos width) := by
  induction width generalizing pos with
  | zero => exact DecodeBlock.empty _ _ _ _
  | succ k ih =>
    apply DecodeBlock.append
    · unfold digitEvents
      apply DecodeBlock.append
      · apply DecodeBlock.cons
        · apply DecodeBlock.scalar; simp
        · apply DecodeBlock.load (by simp)
          simpa using wire pos (by omega)
      · apply DecodeBlock.straight; simp
    · exact ih (pos+1) (by omega)

private theorem long_finish_block {base sp read write} (root : Bool) (kind : Kind) (n capacity : Nat) :
    DecodeBlock base sp read write (longFinishEvents base sp root kind n capacity) := by
  have first : DecodeBlock base sp read write (decodeStraight (base+0x128) sp (if root then 4 else 2)) := by
    apply DecodeBlock.straight; cases root <;> simp
  have advance : DecodeBlock base sp read write (decodeStraight (base+0x138) sp 2) :=
    DecodeBlock.straight _ (by simp)
  have extent : DecodeBlock base sp read write (longExtentEvents base sp root n capacity) := by
    unfold longExtentEvents; apply DecodeBlock.straight
    cases root <;> split <;> simp
  have payload : DecodeBlock base sp read write (longPayloadEvents base sp kind n) := by
    unfold longPayloadEvents; apply DecodeBlock.straight
    cases kind <;> split <;> simp
  unfold longFinishEvents
  dsimp only
  split
  · exact first
  · split
    · exact (first.append advance).append extent
    · split
      · exact (first.append advance).append extent
      · exact ((first.append advance).append extent).append payload

private theorem long_block {base sp source read write} {input : ByteArray} {pos stop width : Nat}
    (root : Bool) (kind : Kind) (positive : 0 < width) (here : pos < stop) (bound : stop ≤ input.size)
    (wire : ∀ i, i < input.size → read (source+BitVec.ofNat 64 i)) :
    DecodeBlock base sp read write (longHeaderEvents base sp source input pos stop kind width root bound) := by
  have first : DecodeBlock base sp read write (decodeStraight (base+BitVec.ofNat 64 (longEntry kind)) sp
      (if kind = .bytes then 3 else 2)) := by apply DecodeBlock.straight; cases kind <;> simp [longEntry]
  have guardBlock : DecodeBlock base sp read write
      (longGuardEvents base sp (source+BitVec.ofNat 64 (pos+1)) width (stop-pos)) :=
    long_guard_block (fun _ => wire _ (by omega))
  have setupBlock : DecodeBlock base sp read write (decodeStraight (base+0x108) sp 3) := DecodeBlock.straight _ (by simp)
  unfold longHeaderEvents
  dsimp only
  split
  next fit =>
    split
    · exact first.append guardBlock
    · exact ((first.append guardBlock).append (setupBlock.append (length_block _ _ (fit.trans bound) wire))).append
        (long_finish_block _ _ _ _)
  next => exact first.append guardBlock

/-- Every header retirement is linked decoder code. Its only data reads are
bytes of the caller's wire payload, including every long-length digit. -/
theorem header_event_access {base sp source read write} {input : ByteArray} {pos stop : Nat}
    (here : pos < stop) (bound : stop ≤ input.size) (root : Bool)
    (wire : ∀ i, i < input.size → read (source+BitVec.ofNat 64 i)) :
    DecodeBlock base sp read write (headerEvents base sp source input pos stop root (input[pos]'(by omega)) bound) := by
  unfold headerEvents
  apply DecodeBlock.append
  · apply DecodeBlock.cons
    · apply DecodeBlock.scalar; simp
    · apply DecodeBlock.cons
      · apply DecodeBlock.load (by simp)
        simpa using wire pos (here.trans_le bound)
      · apply DecodeBlock.cons
        · apply DecodeBlock.scalar; simp
        · apply DecodeBlock.scalar; simp
  · split
    · exact literal_block
    · unfold prefixEvents
      apply DecodeBlock.append classify_block
      split
      · exact short_block _ _ here bound wire
      next wide => exact long_block _ _ (by omega) here bound wire

end Rlp.ARM64
