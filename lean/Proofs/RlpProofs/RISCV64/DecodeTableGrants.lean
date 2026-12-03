import RlpProofs.RISCV64.DecodeAccessTrace
import RlpProofs.RISCV64.DecodeTableEvents

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr)
open Rlp.Baseline (Event Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

abbrev DecodeOperands := List Addr × List Addr

def eventOperands (e : Event) : Option DecodeOperands :=
  if e.reads.isEmpty && e.writes.isEmpty then none else some (e.reads,e.writes)

theorem grant_transport {c p prior} {e f : Event} (a : e.reads = f.reads) (b : e.writes = f.writes)
    (grant : EventGrant c p prior f) : EventGrant c p prior e := by
  unfold EventGrant EventLoans at *
  rw [a,b]
  exact grant

theorem grants_of_operands {c : Call} {p : Placement} {prior : List Addr} {es : List Event} {operands : List DecodeOperands}
    (shape : es.filterMap eventOperands = operands)
    (data : ∀ e : Event, (e.reads,e.writes) ∈ operands → EventGrant c p prior e) : DecodeGrants c p prior es := by
  apply DecodeGrants.of_events
  intro e member
  by_cases bare : e.reads.isEmpty && e.writes.isEmpty
  · obtain ⟨noRead,noWrite⟩ := Bool.and_eq_true_iff.mp bare
    exact grant_transport (List.isEmpty_iff.mp noRead) (List.isEmpty_iff.mp noWrite)
      (EventGrant.bare c p prior 0 0)
  · apply data
    rw [←shape]
    exact List.mem_filterMap.mpr ⟨e,member,by simp [eventOperands,bare]⟩

theorem decode_bare_grants {c : Call} {p : Placement} {prior : List Addr} {es : List Event}
    (shape : es.filterMap eventOperands = []) : DecodeGrants c p prior es := grants_of_operands shape (by simp)

def slotFieldAddr (dest : Addr) (i f : Nat) := dest+BitVec.ofNat 64 (slotOffset i)+BitVec.ofNat 64 f

def storedOperands (dest : Addr) (i : Nat) : List DecodeOperands :=
  [0,8,16,24].map (fun f => ([],addressSpan (slotFieldAddr dest i f) 8))

theorem decode_emit_operands (base dest : Addr) (i : Nat) (k : Kind) :
    (tableTrace base dest i (decodeRecordParts k true)).filterMap eventOperands = storedOperands dest i := by
  cases k <;> simp [storedOperands,slotFieldAddr,tableTrace,tableSite,decodeRecordParts,eventOperands,DecodePart.rows,
    DecodeBlock.sites,DecodePart.offset,DecodePart.instructions,Crypto.HMACSHA256.RISCV64.Op.width,MeasureEventSite.atBase,readSite,writeSite,addressSpan]

theorem decode_emit_initializes (base dest : Addr) (i : Nat) (k : Kind) :
    (tableTrace base dest i (decodeRecordParts k true)).flatMap (·.writes) =
      ([0,8,16,24] : List Nat).flatMap (fun f => addressSpan (slotFieldAddr dest i f) 8) := by
  cases k <;> simp [slotFieldAddr,tableTrace,tableSite,decodeRecordParts,DecodePart.rows,
    DecodeBlock.sites,DecodePart.offset,DecodePart.instructions,Crypto.HMACSHA256.RISCV64.Op.width,MeasureEventSite.atBase,writeSite]

theorem decode_emit_grants {c p prior} (base dest : Addr) (i : Nat) (k : Kind)
    (allowed : ∀ f ∈ ([0,8,16,24] : List Nat), AccessAuthorized c p (.write (slotFieldAddr dest i f) .double)) :
    DecodeGrants c p prior (tableTrace base dest i (decodeRecordParts k true)) := by
  apply grants_of_operands (decode_emit_operands base dest i k)
  intro e ins
  obtain ⟨f,list,eq⟩ := List.mem_map.mp ins
  have r := congrArg Prod.fst eq
  have w := congrArg Prod.snd eq
  exact grant_transport r.symm w.symm (EventGrant.write 0 0 (allowed f list))

theorem decode_close_operands (base dest : Addr) (i : Nat) :
    (tableTrace base dest i [.loadParent,.closeParent,.outerCheck]).filterMap eventOperands =
      [(addressSpan (slotFieldAddr dest i 24) 8,[]),([],addressSpan (slotFieldAddr dest i 24) 8)] := by rfl

theorem decode_restore_operands (base dest : Addr) (i : Nat) :
    (tableTrace base dest i [.restoreParent]).filterMap eventOperands =
      [(addressSpan (slotFieldAddr dest i 8) 8,[]),(addressSpan (slotFieldAddr dest i 16) 8,[])] := by rfl

theorem decode_publish_operands (base dest : Addr) :
    (tableTrace base dest 0 [.publish]).filterMap eventOperands = [([],addressSpan (dest+8) 8),([],addressSpan (dest+16) 8)] := by rfl

theorem decode_test_grants {c p prior} (base dest : Addr) (ps : List DecodePart)
    (test : ps = [] ∨ ps = [.nextOrClose] ∨ ps = [.parentCheck]) : DecodeGrants c p prior (tableTrace base dest 0 ps) := by
  apply decode_bare_grants
  rcases test with rfl|rfl|rfl <;> rfl

theorem decode_refusal_grants {c p prior} (base dest : Addr) (i : Nat) (k : Kind) :
    DecodeGrants c p prior (tableTrace base dest i (decodeRecordParts k false)) := by
  apply decode_bare_grants
  cases k <;> rfl

theorem decode_grant_read_pair {c p prior} {a : Addr} {e : Event} (eq : (e.reads,e.writes) = (addressSpan a 8,[]))
    (allowed : AccessAuthorized c p (.read a .double)) (ready : ∀ x ∈ addressSpan a 8, x ∈ prior) :
    EventGrant c p prior e := grant_transport (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      (EventGrant.read (w:=.double) 0 0 allowed (fun x h => Or.inr (ready x h)))

theorem decode_grant_write_pair {c p prior} {a : Addr} {e : Event} (eq : (e.reads,e.writes) = ([],addressSpan a 8))
    (allowed : AccessAuthorized c p (.write a .double)) :
    EventGrant c p prior e := grant_transport (congrArg Prod.fst eq) (congrArg Prod.snd eq) (EventGrant.write 0 0 allowed)

end Rlp.RISCV64
