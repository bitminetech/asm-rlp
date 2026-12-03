import RlpProofs.X86_64.DecodePath
import RlpProofs.X86_64.DecodeRetire
import RlpProofs.RISCV64.DecodeScanGrants
import RlpProofs.X86_64.TraceMemory

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout
open Crypto.RISCV64 (Width)

def decodeOutputByte (c : Call) (ptr : Val) := ∃ region ∈ c.mutableRegions, region.Contains ptr

/-- No data operand of the scan is borrowed from the x86 ABI stack. Use the
    equivalent decoder loan with an empty stack to make that fact explicit. -/
def decodeDataPlacement (p : Placement) : Placement := {p with stack := ⟨0,0⟩}

theorem no_decode_data_stack (p : Placement) (a : Val) : ¬ (decodeDataPlacement p).stack.Contains a := by
  simp [decodeDataPlacement,Region.Contains]

structure DecodeTransferRights (c : Call) (t : DecodeTransfer) : Prop where
  read : ∀ a (w : Width), t.1 = RISCV64.addressSpan a w.bytes → ∀ j < w.bytes,
    RISCV64.DecodeReadable c (a+BitVec.ofNat 64 j) ∨ decodeOutputByte c (a+BitVec.ofNat 64 j)
  write : ∀ a (w : Width), t.2 = RISCV64.addressSpan a w.bytes → ∀ j < w.bytes,
    decodeOutputByte c (a+BitVec.ofNat 64 j)

def decodeGrantedTransfers (c : Call) (prior : List Val) : List DecodeTransfer → Prop
  | [] => True
  | t::rest => DecodeTransferRights c t ∧ (∀ a ∈ t.1, RISCV64.DecodeReadable c a ∨ a ∈ prior) ∧
      decodeGrantedTransfers c (t.2++prior) rest

private theorem decoder_span_rights {c : Call} {p : Placement} {e : Baseline.Event}
    (rights : RISCV64.EventLoans c (decodeDataPlacement p) e) : DecodeTransferRights c (e.reads,e.writes) := by
  constructor
  · intro a w he j bounds
    have own := ((rights.1 a w he).2 j bounds).2
    rcases own with inp | hdr | stk | buf
    · exact .inl (.inl inp)
    · exact .inl (.inr hdr)
    · exact False.elim (no_decode_data_stack p _ stk)
    · exact .inr buf
  · intro a w he j bounds
    exact ((rights.2 a w he).2 j bounds).resolve_left (no_decode_data_stack p _)

theorem decode_granted_transfers {c : Call} {p : Placement} {prior : List Val} {es : List Baseline.Event}
    (granted : RISCV64.DecodeGrants c (decodeDataPlacement p) prior es) :
    decodeGrantedTransfers c prior (es.flatMap decodeEventTransfers) := by
  induction es generalizing prior with
  | nil => trivial
  | cons e tail ih =>
    have tailGrant : RISCV64.DecodeGrants c (decodeDataPlacement p) (e.writes++prior) tail :=
      ⟨fun n h => granted.loans n (List.mem_cons_of_mem _ h),granted.history.2.2⟩
    have next := ih tailGrant
    by_cases empty : e.reads.isEmpty && e.writes.isEmpty
    · have both : e.reads.isEmpty = true ∧ e.writes.isEmpty = true := by simpa only [Bool.and_eq_true] using empty
      have noReads : e.reads = [] := List.isEmpty_iff.mp both.1
      have noWrites : e.writes = [] := List.isEmpty_iff.mp both.2
      simpa [List.flatMap_cons,decodeEventTransfers,noReads,noWrites] using next
    · simpa only [List.flatMap_cons,decodeEventTransfers,if_neg empty,List.cons_append,List.nil_append,decodeGrantedTransfers]
        using And.intro (decoder_span_rights (granted.loans e List.mem_cons_self)) (And.intro granted.history.1 next)

theorem decode_read_right {c : Call} {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target .decode c p a s) {ptr : Val} (right : RISCV64.DecodeReadable c ptr ∨ decodeOutputByte c ptr) :
    a.readable ptr := by
  rcases right with (inp|hdr)|buf
  · exact entry.2.2.1.2.2.2.2.2.2.2.1 _ (.inl inp)
  · exact entry.2.2.1.2.2.2.2.2.2.2.1 _ (.inr (.inl hdr))
  · exact (entry.2.2.1.2.2.2.2.2.2.2.2 _ (.inr buf)).1

theorem decode_write_right {c : Call} {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target .decode c p a s) {ptr : Val} (right : decodeOutputByte c ptr) :
    a.writable ptr ∧ ¬p.code.Contains ptr := by
  refine ⟨(entry.2.2.1.2.2.2.2.2.2.2.2 _ (.inr right)).2,?_⟩
  obtain ⟨region,member,inside⟩ := right
  intro inCode
  exact entry.2.2.1.2.2.2.2.2.1.2 region (by simp [member]) p.code (by simp) ptr ⟨inside,inCode⟩

end Rlp.X86_64
