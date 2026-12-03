import RlpProofs.RISCV64.EncodeMeasuredWords
import RlpProofs.RISCV64.ObservationSafety
import RlpProofs.RISCV64.EncodeSitesMembership
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

/-- Each read was already initialized when an encoder phase began. Writes
within the phase can only enlarge that set. -/
def EncoderReads (c : Call) (p : Placement) (known : Addr → Prop) (rows : List (CPU × Op)) : Prop :=
  ∀ row ∈ rows, ∀ a ∈ (observation row.2 row.1).reads,
    c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ known a

theorem EncoderReads.append {c : Call} {p : Placement} {known : Addr → Prop}
    {head tail : List (CPU × Op)} (first : EncoderReads c p known head)
    (second : EncoderReads c p known tail) : EncoderReads c p known (head ++ tail) := by
  intro row visited a read
  rcases List.mem_append.mp visited with before | after
  · exact first row before a read
  · exact second row after a read

theorem EncoderReads.widen {c : Call} {p : Placement} {known larger : Addr → Prop}
    {rows : List (CPU × Op)} (scope : EncoderReads c p known rows)
    (through : ∀ a, known a → larger a) : EncoderReads c p larger rows := by
  intro row visited a read
  rcases scope row visited a read with input | header | link | held
  · exact Or.inl input
  · exact Or.inr (Or.inl header)
  · exact Or.inr (Or.inr (Or.inl link))
  · exact Or.inr (Or.inr (Or.inr (through a held)))

theorem EncoderReads.initialized {c : Call} {p : Placement} {known : Addr → Prop}
    {rows : List (CPU × Op)} (scope : EncoderReads c p known rows)
    {written : List Addr} (before : ∀ a, known a → a ∈ written) :
    ReadsAfterWrites c p written (rows.map fun row => observation row.2 row.1) := by
  induction rows generalizing written with
  | nil => exact True.intro
  | cons row rows ih =>
    refine ⟨?_, ih (fun step visited => scope step (List.mem_cons_of_mem _ visited))
      (fun a held => List.mem_append_right _ (before a held))⟩
    intro a read
    rcases scope row List.mem_cons_self a read with input | header | link | held
    · exact Or.inl input
    · exact Or.inr (Or.inl header)
    · exact Or.inr (Or.inr (Or.inl link))
    · exact Or.inr (Or.inr (Or.inr (before a held)))

theorem EncoderReads.of_operands {c : Call} {p : Placement} {known : Addr → Prop}
    {rows : List (CPU × Op)}
    (every : ∀ row ∈ rows, ∀ (addr : Addr) (width : Crypto.RISCV64.Width),
      Access.read addr width ∈ row.2.accesses row.1 →
        ∀ j < width.bytes,
          let a := addr + BitVec.ofNat 64 j
          c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ known a) :
    EncoderReads c p known rows := by
  intro row member a contained
  unfold observation at contained
  obtain ⟨access,requested,here⟩ := List.mem_flatMap.mp contained
  cases access with
  | fetch | write => cases here
  | read addr width =>
    obtain ⟨j,small,eq⟩ := List.mem_map.mp here
    rw [← eq]
    exact every row member addr width requested j (List.mem_range.mp small)

theorem EncoderReads.fetch_rows {c : Call} {p : Placement} {known : Addr → Prop}
    (s : CPU) (sites : List (Nat × Op)) (quiet : sites.all (fun row => encoderFetchOnly row.2) = true) :
    EncoderReads c p known (positionRows s sites) := by
  apply EncoderReads.of_operands
  intro row member addr width here
  have decoded := position_row_sites member
  obtain ⟨site,seen,same⟩ := List.mem_map.mp decoded
  have fetchOnly : encoderFetchOnly row.2 = true := same ▸ (List.all_eq_true.mp quiet site seen)
  rw [encoder_fetch_only_access _ _ fetchOnly] at here
  cases List.mem_singleton.mp here

theorem EncoderReads.from_blocks {c : Call} {p : Placement} {known : Addr → Prop}
    {base : Addr} {rows : List (CPU × Op)} {sites : List MeasureEventSite}
    (actual : blockObservations rows = sites.map (MeasureEventSite.atBase base))
    (reads : ∀ site ∈ sites, ∀ a ∈ site.reads,
      c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ known a) :
    EncoderReads c p known rows := by
  intro row visited a source
  have appears : stripEvent (observation row.2 row.1) ∈ blockObservations rows :=
    List.mem_map.mpr ⟨row,visited,rfl⟩
  rw [actual] at appears
  obtain ⟨site,member,image⟩ := List.mem_map.mp appears
  have h : site.reads = (observation row.2 row.1).reads := congrArg Event.reads image
  exact reads site member a (Eq.mpr (congrArg (fun xs => a ∈ xs) h) source)

#print axioms EncoderReads.initialized

end Rlp.RISCV64
