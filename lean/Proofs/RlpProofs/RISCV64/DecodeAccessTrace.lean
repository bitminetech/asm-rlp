import RlpProofs.RISCV64.DecodeEventLoans
import RlpProofs.ARM64.DecodeScanAccess

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr Width)
open Rlp.Layout (Call)
open Rlp.Baseline (Placement Event)

def DecodeReadable (c : Call) (a : Addr) := c.inputReadable a ∨ c.headerReadable a

structure DecodeGrants (c : Call) (p : Placement) (prior : List Addr) (events : List Event) : Prop where
  loans : ∀ e ∈ events, EventLoans c p e
  history : ARM64.AccessTrace (DecodeReadable c) (fun _ => True) prior events

def EventGrant (c : Call) (p : Placement) (prior : List Addr) (e : Event) :=
  EventLoans c p e ∧ ∀ a ∈ e.reads, DecodeReadable c a ∨ a ∈ prior

theorem DecodeGrants.of_events {c p prior es} (all : ∀ e ∈ es, EventGrant c p prior e) : DecodeGrants c p prior es :=
  ⟨fun e h => (all e h).1,ARM64.AccessTrace.of_bounds (fun e h => (all e h).2) (fun _ _ _ _ => True.intro)⟩

theorem DecodeGrants.chain {c p prior a b} (pre : DecodeGrants c p prior a)
    (post : DecodeGrants c p (a.flatMap (·.writes)++prior) b) : DecodeGrants c p prior (a++b) :=
  ⟨fun e h => (List.mem_append.mp h).elim (pre.loans e) (post.loans e),pre.history.append post.history⟩

theorem DecodeGrants.append {c p prior a b} (pre : DecodeGrants c p prior a) (post : DecodeGrants c p prior b) :
    DecodeGrants c p prior (a++b) :=
  pre.chain ⟨post.loans,post.history.prior_mono (fun _ h => List.mem_append_right _ h)⟩

theorem DecodeGrants.nil (c : Call) (p : Placement) (prior : List Addr) : DecodeGrants c p prior [] :=
  ⟨by simp,trivial⟩

theorem decode_prior_reads {c p prior es} (h : DecodeGrants c p prior es) : ReadsAfterWrites c p prior es := by
  have hist := h.history
  clear h
  induction es generalizing prior with
  | nil => trivial
  | cons e es ih =>
    refine ⟨?_,ih hist.2.2⟩
    intro x seen
    rcases hist.1 x seen with (input|header)|earlier
    · exact .inl input
    · exact .inr (.inl header)
    · exact .inr (.inr (.inr earlier))

theorem EventGrant.bare (c : Call) (p : Placement) (prior : List Addr) (base : Addr) (off : Nat) :
    EventGrant c p prior (MeasureEventSite.atBase base ⟨off,[],[]⟩) := ⟨EventLoans.bare _ _ _ _,by simp [MeasureEventSite.atBase]⟩

theorem EventGrant.read {c : Call} {p : Placement} {prior : List Addr} (base : Addr) (off : Nat) {a : Addr} {w : Width}
    (allowed : AccessAuthorized c p (.read a w)) (eligible : ∀ x ∈ addressSpan a w.bytes, DecodeReadable c x ∨ x ∈ prior) :
    EventGrant c p prior ((readSite off a w.bytes).atBase base) := ⟨EventLoans.read base off allowed,eligible⟩

theorem EventGrant.write {c : Call} {p : Placement} {prior : List Addr} (base : Addr) (off : Nat) {a : Addr}
    (allowed : AccessAuthorized c p (.write a .double)) :
    EventGrant c p prior ((writeSite off a).atBase base) := ⟨EventLoans.write base off allowed,by simp [writeSite,MeasureEventSite.atBase]⟩

theorem EventGrant.wire {c : Call} {p : Placement} {prior : List Addr} (base : Addr) (off : Nat) {a : Addr}
    (held : p.footprint c a) (input : c.inputReadable a) :
    EventGrant c p prior ((readSite off a 1).atBase base) := by
  refine EventGrant.read (w:=.byte) base off ⟨by exact Nat.mod_one _,?_⟩ ?_
  · intro j h
    have zero : j = 0 := by change j < 1 at h; omega
    simpa [zero] using And.intro held (Or.inl input : c.inputReadable a ∨ _)
  · intro x member
    have eq : x = a := by simpa [addressSpan,Crypto.RISCV64.Width.bytes] using member
    exact eq ▸ Or.inl (Or.inl input)

end Rlp.RISCV64
