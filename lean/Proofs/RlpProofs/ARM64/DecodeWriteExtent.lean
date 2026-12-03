import RlpProofs.ARM64.DecodeWrites

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout

/-- On success the decoder exposes only the rows in the returned table. On
failure a partially constructed row may occupy any of the available slots. -/
def decodeExtent (cap : Nat) : Result (Array Record) → Nat
  | .error _ => cap
  | .ok rows => rows.size

def DecodeWrite.inExtent (cap : Nat) (result : Result (Array Record)) : DecodeWrite → Prop
  | .record i _ | .close i _ => i < decodeExtent cap result
  | .publish n => ∃ rows, result = .ok rows ∧ rows.size = n

private theorem add_record {cap : Nat} {result : Result (Array Record)} {rows : Array Record}
    {writes : List DecodeWrite} {row : Record}
    (next : rows.size+1 ≤ decodeExtent cap result ∧ ∀ op ∈ writes, DecodeWrite.inExtent cap result op) :
    rows.size ≤ decodeExtent cap result ∧
      ∀ op ∈ (DecodeWrite.record rows.size row :: writes), DecodeWrite.inExtent cap result op := by
  refine ⟨by omega,?_⟩
  intro op member
  rcases List.mem_cons.mp member with rfl | tail
  · change rows.size < decodeExtent cap result
    omega
  · exact next.2 _ tail

/-- All writes of the reference-directed machine trace fit the actual
published result, even when list backlinks are overwritten many levels later. -/
theorem scan_write_extent (input : ByteArray) (cap pos stop : Nat) (bound : stop ≤ input.size)
    (fs : List (Frame input.size)) (rows : Array Record) (fits : rows.size ≤ cap)
    (openSlots : ∀ f ∈ fs, f.index < rows.size) :
    let result := scan input cap pos stop bound fs rows
    rows.size ≤ decodeExtent cap result ∧
      ∀ op ∈ scanWrites input cap pos stop bound fs rows.size, DecodeWrite.inExtent cap result op := by
  dsimp only
  rw [scan.eq_def,scanWrites.eq_def]
  split
  next here =>
    simp only [dif_pos here]
    cases parsed : readHeader input pos stop here bound fs.isEmpty with
    | error err => exact ⟨fits,by simp⟩
    | ok head =>
      by_cases full : rows.size ≥ cap
      · simp only [if_pos full]
        exact ⟨fits,by simp⟩
      simp only [if_neg full]
      let grown := rows.push ⟨head.kind,head.start,head.length,1⟩
      have size : grown.size = rows.size+1 := by simp [grown]
      have room : grown.size ≤ cap := by omega
      have older : ∀ f ∈ fs, f.index < grown.size := fun f member => by have := openSlots f member; omega
      cases hk : head.kind with
      | bytes =>
        have progress := head.progress
        have inside := head.inside
        have later := scan_write_extent input cap (head.start+head.length) stop bound fs grown room older
        rw [size] at later
        apply add_record
        simpa only [grown,hk] using later
      | list =>
        have progress := head.listProgress hk
        have inside := head.inside
        have stack : ∀ f ∈ (⟨rows.size,stop,bound⟩::fs : List (Frame input.size)), f.index < grown.size := by
          intro f member
          rcases List.mem_cons.mp member with rfl | rest
          · simpa only using (show rows.size < grown.size by omega)
          · exact older _ rest
        have later := scan_write_extent input cap head.start (head.start+head.length) (head.inside.trans bound)
          (⟨rows.size,stop,bound⟩::fs) grown room stack
        rw [size] at later
        apply add_record
        simpa only [grown,hk] using later
  next done =>
    simp only [dif_neg done]
    cases fs with
    | nil =>
      refine ⟨Nat.le_refl _,?_⟩
      intro op member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨rows,rfl,rfl⟩
    | cons f rest =>
      let closed := rows.modify f.index fun r => {r with items := rows.size-f.index}
      have size : closed.size = rows.size := by simp [closed]
      have later := scan_write_extent input cap pos f.stop f.bound rest closed (by simpa [size] using fits)
        (fun g member => by rw [size]; exact openSlots g (List.mem_cons_of_mem _ member))
      rw [size] at later
      refine ⟨later.1,?_⟩
      intro op member
      rcases List.mem_cons.mp member with rfl | tail
      · exact (openSlots f List.mem_cons_self).trans_le later.1
      · exact later.2 _ tail
termination_by (input.size-pos,fs.length)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp_all
    | apply Prod.Lex.left; omega

end Rlp.ARM64
