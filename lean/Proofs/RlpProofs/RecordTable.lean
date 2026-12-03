import RlpReference.Layout

namespace Rlp.Layout
open Rlp.Reference
open Crypto.Baseline (Memory Address)

def slotOffset (i : Nat) : Nat := 24+32*i

/-- Only slots already written by the decoder have a semantic interpretation.
Unused output space and the initial header suffix are arbitrary. -/
def RecordsAt (m : Memory) (base : Address) (rs : Array Record) : Prop :=
  ∀ (i : Nat) (inside : i < rs.size), RecordAt m base (slotOffset i) rs[i]

theorem RecordsAt.empty (m : Memory) (base : Address) : RecordsAt m base #[] := by
  intro i inside
  simp at inside

theorem RecordsAt.append {m : Memory} {base : Address} {rs : Array Record} (r : Record)
    (previous : RecordsAt m base rs) (newRow : RecordAt m base (slotOffset rs.size) r) :
    RecordsAt m base (rs.push r) := by
  intro i hi
  by_cases old : i < rs.size
  · rw [Array.getElem_push_lt old]
    exact previous i old
  · have eq : i = rs.size := by simp at hi; omega
    subst i
    simpa using newRow

end Rlp.Layout
