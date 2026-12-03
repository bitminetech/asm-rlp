import RlpProofs.RISCV64.ScopedControl
import RlpProofs.RISCV64.MeasureEventBlocks
import RlpProofs.RISCV64.ObservationSafety

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Access Addr Width)
open Rlp.Baseline (Event Placement)
open Rlp.Layout (Call)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- Scalar RLP instructions have at most one data operand. Its address and
width are recoverable from the byte list recorded for the architectural event. -/
def EventLoans (c : Call) (p : Placement) (e : Event) : Prop :=
  (∀ a w, e.reads = addressSpan a w.bytes → AccessAuthorized c p (.read a w)) ∧
  (∀ a w, e.writes = addressSpan a w.bytes → AccessAuthorized c p (.write a w))

private theorem scalar_event_operand (i : Op) (s : CPU) (a : Access) (hit : a ∈ i.accesses s) :
    match a with
    | .fetch .. => True
    | .read base width => (observation i s).reads = addressSpan base width.bytes
    | .write base width => (observation i s).writes = addressSpan base width.bytes := by
  have generic {n : Nat} {data : List Access} (shape : i.accesses s = .fetch s.pc n::data)
      (onlyData : data = [] ∨ (∃ ptr w, data = [.read ptr w]) ∨ ∃ ptr w, data = [.write ptr w]) :
      match a with
      | .fetch .. => True
      | .read base width => (observation i s).reads = addressSpan base width.bytes
      | .write base width => (observation i s).writes = addressSpan base width.bytes := by
    rw [shape] at hit
    rcases List.mem_cons.mp hit with rfl | mem
    · trivial
    rcases onlyData with rfl | ⟨ptr,w,rfl⟩ | ⟨ptr,w,rfl⟩
    · contradiction
    · obtain rfl := List.mem_singleton.mp mem
      simp [observation,shape]
    · obtain rfl := List.mem_singleton.mp mem
      simp [observation,shape]
  apply generic (n:=i.width) (data:=(i.accesses s).drop 1)
  · cases i with
    | shiftRight => rfl
    | core pol =>
      cases pol with
      | mul | sltu => rfl
      | core cha =>
        cases cha with
        | addImmediateWord => rfl
        | core sha => cases sha <;> rfl
  · cases i with
    | shiftRight => exact .inl rfl
    | core pol =>
      cases pol with
      | mul | sltu => exact .inl rfl
      | core cha =>
        cases cha with
        | addImmediateWord => exact .inl rfl
        | core sha =>
          cases sha with
          | sub | jal | lui => exact .inl rfl
          | scalar ins =>
            obtain ⟨op,w⟩ := ins
            cases op <;> first | exact .inl rfl | exact .inr (.inl ⟨_,_,rfl⟩) | exact .inr (.inr ⟨_,_,rfl⟩)

theorem authorized_of_event_loans {c : Call} {p : Placement} {rows : List (CPU × Op)}
    (loans : ∀ e ∈ blockObservations rows, EventLoans c p e) : AuthorizedRows c p rows := by
  intro row inRows a hit
  have grant := loans (stripEvent (observation row.2 row.1)) (List.mem_map.mpr ⟨row,inRows,rfl⟩)
  have shape := scalar_event_operand row.2 row.1 a hit
  cases a with
  | fetch => trivial
  | read => exact grant.1 _ _ shape
  | write => exact grant.2 _ _ shape

private theorem span_unique {a b : Addr} {w v : Width} (same : addressSpan a w.bytes = addressSpan b v.bytes) :
    a = b ∧ w = v := by
  have length := congrArg List.length same
  simp [addressSpan] at length
  have sizes : w = v := by cases w <;> cases v <;> first | rfl | contradiction
  subst v
  refine ⟨?_,rfl⟩
  have start := congrArg List.head? same
  cases w <;> simpa [addressSpan,Crypto.RISCV64.Width.bytes,List.range_succ] using start

private theorem span_nonempty (a : Addr) (w : Width) : [] ≠ addressSpan a w.bytes := by
  intro no
  have count := congrArg List.length no
  cases w <;> simp [addressSpan,Crypto.RISCV64.Width.bytes] at count

theorem EventLoans.bare (c : Call) (p : Placement) (base : Addr) (off : Nat) :
    EventLoans c p (MeasureEventSite.atBase base ⟨off,[],[]⟩) :=
  ⟨fun a w hit => False.elim (span_nonempty a w hit),fun a w hit => False.elim (span_nonempty a w hit)⟩

theorem EventLoans.read {c : Call} {p : Placement} (base : Addr) (off : Nat) {a : Addr} {w : Width}
    (allowed : AccessAuthorized c p (.read a w)) :
    EventLoans c p ((readSite off a w.bytes).atBase base) := by
  refine ⟨?_,fun b v hit => False.elim (span_nonempty b v hit)⟩
  intro b v eq
  obtain ⟨rfl,rfl⟩ := span_unique eq
  exact allowed

theorem EventLoans.write {c : Call} {p : Placement} (base : Addr) (off : Nat) {a : Addr}
    (allowed : AccessAuthorized c p (.write a .double)) :
    EventLoans c p ((writeSite off a).atBase base) := by
  refine ⟨fun b v hit => False.elim (span_nonempty b v hit),?_⟩
  intro b v eq
  obtain ⟨rfl,rfl⟩ := span_unique (w:=.double) eq
  exact allowed

end Rlp.RISCV64
