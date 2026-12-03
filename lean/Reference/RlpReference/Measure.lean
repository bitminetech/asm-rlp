import RlpReference.Types

namespace Rlp.Reference

/-- Record lookup is total. All pointers followed for well-formed input are in range. -/
def recordAt (rs : Array Record) (i : Nat) : Record := rs[i]?.getD default

/-- Direct children are consecutive subtrees in pre-order, ending at the parent's end. -/
inductive Partition (rs : Array Record) : Nat → Nat → Prop
  | done (stop : Nat) : Partition rs stop stop
  | next {i stop : Nat} (inside : i < rs.size) (positive : 0 < (recordAt rs i).items)
      (rest : Partition rs (i + (recordAt rs i).items) stop) : Partition rs i stop

/-- The type accepts byte aliases and places no restrictions on list payload fields. -/
structure WellFormed (rs : Array Record) (data : ByteArray) : Prop where
  nonempty : 0 < rs.size
  root : (recordAt rs 0).items = rs.size
  record : ∀ i, i < rs.size →
    let r := recordAt rs i
    0 < r.items ∧ i + r.items ≤ rs.size ∧
    match r.kind with
    | .bytes => r.items = 1 ∧ r.offset + r.length ≤ data.size
    | .list => Partition rs (i+1) (i+r.items)

def childIndices (rs : Array Record) (first stop : Nat) : List Nat :=
  if first < stop then
    first :: childIndices rs (first + max 1 (recordAt rs first).items) stop
  else []
termination_by stop - first
decreasing_by have := Nat.le_max_left 1 (recordAt rs first).items; omega

def childrenOf (rs : Array Record) (i : Nat) : List Nat :=
  childIndices rs (i+1) (i+(recordAt rs i).items)

def leafLength (data : ByteArray) (offset length : Nat) : Nat :=
  if length = 1 && data[offset]! < 0x80 then 1 else prefixSize length + length

def recordLength (rs : Array Record) (data : ByteArray) (i : Nat) (lengthAt : Nat → Nat) : Nat :=
  let r := recordAt rs i
  match r.kind with
  | .bytes => leafLength data r.offset r.length
  | .list =>
    let payload := ((childrenOf rs i).map lengthAt).sum
    prefixSize payload + payload

/-- Compute each natural-number length once. The table is indexed in pre-order. -/
def measureFrom (rs : Array Record) (data : ByteArray) : Nat → Array Nat → Array Nat
  | 0, acc => acc
  | i+1, acc =>
    let n := recordLength rs data i (fun j => acc[j]?.getD 0)
    measureFrom rs data i (acc.setIfInBounds i n)

def lengths (rs : Array Record) (data : ByteArray) : Array Nat :=
  measureFrom rs data rs.size (Array.replicate rs.size 0)

theorem childIndices_bounds (rs : Array Record) (first stop j : Nat)
    (mem : j ∈ childIndices rs first stop) : first ≤ j ∧ j < stop := by
  rw [childIndices] at mem
  split at mem
  next h =>
    rcases List.mem_cons.mp mem with eq | tail
    · omega
    · have := childIndices_bounds rs _ stop j tail
      omega
  next => simp at mem
termination_by stop - first
decreasing_by have := Nat.le_max_left 1 (recordAt rs first).items; omega

theorem measureFrom_size (rs : Array Record) (data : ByteArray) (i : Nat) (a : Array Nat) :
    (measureFrom rs data i a).size = a.size := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => simp [measureFrom, ih]

@[simp] theorem lengths_size (rs : Array Record) (data : ByteArray) :
    (lengths rs data).size = rs.size := by simp [lengths, measureFrom_size]

theorem measureFrom_keeps (rs : Array Record) (data : ByteArray) (i j : Nat) (a : Array Nat)
    (above : i ≤ j) : (measureFrom rs data i a)[j]? = a[j]? := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    simp only [measureFrom, ih _ (by omega : i ≤ j)]
    simp [show i ≠ j by omega]

theorem recordLength_congr (rs : Array Record) (data : ByteArray) (i : Nat) (f g : Nat → Nat)
    (same : ∀ j, i < j → f j = g j) : recordLength rs data i f = recordLength rs data i g := by
  have eq : (childrenOf rs i).map f = (childrenOf rs i).map g := by
    apply List.map_congr_left
    intro j mem
    exact same j (childIndices_bounds rs _ _ j mem).1
  cases kind : (recordAt rs i).kind <;> simp [recordLength, kind, eq]

theorem measureFrom_recurrence (rs : Array Record) (data : ByteArray) (count i : Nat)
    (a : Array Nat) (computed : i < count) (inside : count ≤ a.size) :
    (measureFrom rs data count a)[i]? = some (recordLength rs data i
      (fun j => (measureFrom rs data count a)[j]?.getD 0)) := by
  induction count generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [measureFrom]
    by_cases head : i = k
    · subst i
      rw [measureFrom_keeps _ _ _ _ _ (Nat.le_refl k)]
      simp only [Array.getElem?_setIfInBounds]
      have h : k < a.size := by omega
      simp [h]
      apply recordLength_congr
      intro j later
      rw [measureFrom_keeps _ _ _ _ _ (by omega)]
      simp [show k ≠ j by omega]
    · exact ih _ (by omega) (by simp; omega)

theorem lengths_recurrence (rs : Array Record) (data : ByteArray) (i : Nat) (h : i < rs.size) :
    (lengths rs data)[i]? = some (recordLength rs data i (fun j => (lengths rs data)[j]?.getD 0)) :=
  measureFrom_recurrence rs data _ i _ h (by simp)

theorem Partition.ordered {rs : Array Record} {first stop : Nat} (part : Partition rs first stop) :
    first ≤ stop := by induction part <;> omega

/-- Every descendant of a list is covered by a direct child. -/
theorem Partition.covers {rs : Array Record} {first stop j : Nat} (part : Partition rs first stop)
    (lo : first ≤ j) (hi : j < stop) :
    ∃ child ∈ childIndices rs first stop, child ≤ j ∧ j < child+(recordAt rs child).items := by
  induction part with
  | done => omega
  | @next i stop inside positive rest ih =>
    have bound := rest.ordered
    rw [childIndices, if_pos (by omega), Nat.max_eq_right positive]
    by_cases h : j < i+(recordAt rs i).items
    · exact ⟨i, List.mem_cons_self, lo, h⟩
    · obtain ⟨k, member, lower, upper⟩ := ih (by omega) hi
      exact ⟨k, List.mem_cons_of_mem _ member, lower, upper⟩

private theorem member_le_sum {x : Nat} {xs : List Nat} (member : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at member
  | cons y ys ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst x; simp
    · have := ih tail; simp only [List.sum_cons]; omega

theorem child_subtree_le {rs : Array Record} {data : ByteArray} {i j : Nat}
    (inside : i < rs.size) (kind : (recordAt rs i).kind = .list) (child : j ∈ childrenOf rs i) :
    (lengths rs data)[j]?.getD 0 ≤ (lengths rs data)[i]?.getD 0 := by
  let size := fun (k : Nat) => (lengths rs data)[k]?.getD 0
  have member : size j ∈ (childrenOf rs i).map size := List.mem_map.mpr ⟨j, child, rfl⟩
  have le := member_le_sum member
  rw [lengths_recurrence _ _ _ inside]
  simp only [Option.getD_some, recordLength, kind]
  exact Nat.le_trans le (Nat.le_add_left _ _)

theorem subtree_le {rs : Array Record} {data : ByteArray} (wf : WellFormed rs data)
    (i j : Nat) (inside : i < rs.size) (lo : i ≤ j) (hi : j < i+(recordAt rs i).items) :
    (lengths rs data)[j]?.getD 0 ≤ (lengths rs data)[i]?.getD 0 := by
  by_cases same : i = j
  · simp [same]
  obtain ⟨_, fits, fields⟩ := wf.record i inside
  cases kind : (recordAt rs i).kind with
  | bytes =>
    simp only [kind] at fields
    omega
  | list =>
    simp only [kind] at fields
    obtain ⟨k, mem, lower, upper⟩ := fields.covers (by omega : i+1 ≤ j) hi
    have bounds := childIndices_bounds rs _ _ k mem
    exact Nat.le_trans (subtree_le wf k j (by omega) lower upper) (child_subtree_le inside kind mem)
termination_by rs.size - i
decreasing_by omega

theorem subtree_le_root {rs : Array Record} {data : ByteArray}
    (wf : WellFormed rs data) (j : Nat) (inside : j < rs.size) :
    (lengths rs data)[j]?.getD 0 ≤ (lengths rs data)[0]?.getD 0 :=
  subtree_le wf 0 j wf.nonempty (Nat.zero_le _) (by simpa [wf.root] using inside)

end Rlp.Reference
