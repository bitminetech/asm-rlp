import RlpProofs.X86_64.DecodeTransferRights

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout
open Crypto.RISCV64 (Width)

private theorem decode_shape_cases (e : Event) (shaped : decodeRawShape e = true) :
    ∃ pc n, e.accesses = [⟨.fetch,pc,n⟩] ∨
      (∃ (ptr : Val) (w : Width), e.accesses = [⟨.fetch,pc,n⟩,⟨.read,ptr,w.bytes⟩]) ∨
      ∃ (ptr : Val) (w : Width), e.accesses = [⟨.fetch,pc,n⟩,⟨.write,ptr,w.bytes⟩] := by
  cases xs : e.accesses with
  | nil => simp [decodeRawShape,xs] at shaped
  | cons first data =>
    obtain ⟨kind,pc,n⟩ := first
    cases kind <;> simp only [decodeRawShape,xs,Bool.false_eq_true] at shaped
    refine ⟨pc,n,?_⟩
    cases data with
    | nil => exact .inl rfl
    | cons second rest =>
      obtain ⟨kind,ptr,width⟩ := second
      cases rest with
      | cons z zs => cases kind <;> contradiction
      | nil =>
        cases kind with
        | fetch => contradiction
        | read =>
          change decide (width=1 ∨ width=8) = true at shaped
          rcases of_decide_eq_true shaped with rfl|rfl
          · exact .inr (.inl ⟨ptr,.byte,rfl⟩)
          · exact .inr (.inl ⟨ptr,.double,rfl⟩)
        | write =>
          change decide (width=1 ∨ width=8) = true at shaped
          rcases of_decide_eq_true shaped with rfl|rfl
          · exact .inr (.inr ⟨ptr,.byte,rfl⟩)
          · exact .inr (.inr ⟨ptr,.double,rfl⟩)

theorem decode_raw_event_grant {c : Call} {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target .decode c p a s) (e : Event) (shape : decodeRawShape e = true)
    (rights : DecodeTransferRights c (e.public.reads,e.public.writes)) :
    DecodeEventGranted a p e := by
  obtain ⟨pc,n,empty|⟨ptr,w,read⟩|⟨ptr,w,write⟩⟩ := decode_shape_cases e shape
  · intro access h diff
    simp only [empty,List.mem_singleton] at h
    exact False.elim (diff (h ▸ rfl))
  · have lanes := rights.read ptr w (by simp [Event.public,read,Access.addresses,RISCV64.addressSpan])
    intro access member data
    rcases List.mem_cons.mp (read ▸ member) with rfl|q
    · contradiction
    obtain rfl := List.mem_singleton.mp q
    exact ⟨permits_of_lanes _ .read _ _ (fun j h => decode_read_right entry (lanes j h)),fun bad => by cases bad⟩
  · have lanes := rights.write ptr w (by simp [Event.public,write,Access.addresses,RISCV64.addressSpan])
    intro access member data
    rcases List.mem_cons.mp (write ▸ member) with rfl|q
    · contradiction
    obtain rfl := List.mem_singleton.mp q
    refine ⟨permits_of_lanes _ .write _ _ (fun j h => (decode_write_right entry (lanes j h)).1),?_⟩
    intro _ z hz
    obtain ⟨j,bound,rfl⟩ := List.mem_map.mp hz
    exact (decode_write_right entry (lanes j (List.mem_range.mp bound))).2

private theorem decode_empty_rights (c : Call) : DecodeTransferRights c ([],[]) := by
  constructor <;> intro a w eq <;> cases w <;>
    simp [RISCV64.addressSpan,Width.bytes] at eq

private theorem decode_pop_rights {c : Call} {prior : List Val} (e : Event) (rest : List DecodeTransfer)
    (ok : decodeGrantedTransfers c prior (decodeRawTransfer e ++ rest)) :
    DecodeTransferRights c (e.public.reads,e.public.writes) ∧
      (∀ a ∈ e.public.reads,RISCV64.DecodeReadable c a ∨ a ∈ prior) ∧
      decodeGrantedTransfers c (e.public.writes++prior) rest := by
  by_cases empty : e.public.reads.isEmpty && e.public.writes.isEmpty
  · have both : e.public.reads.isEmpty = true ∧ e.public.writes.isEmpty = true := by simpa only [Bool.and_eq_true] using empty
    have reads := List.isEmpty_iff.mp both.1
    have writes := List.isEmpty_iff.mp both.2
    simp only [decodeRawTransfer,decodeEventTransfers,if_pos empty,List.nil_append] at ok
    simp only [reads,writes,List.not_mem_nil,false_implies,implies_true,List.nil_append,true_and]
    exact ⟨decode_empty_rights c,ok⟩
  · exact (by simpa only [decodeRawTransfer,decodeEventTransfers,if_neg empty,List.cons_append,List.nil_append,decodeGrantedTransfers] using ok)

theorem decode_native_loans {c : Call} {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target .decode c p a s) (es : List Event) (prior : List Val)
    (actual : es.all decodeRawShape = true)
    (rights : decodeGrantedTransfers c prior (es.flatMap decodeRawTransfer)) :
    (∀ e ∈ es, DecodeEventGranted a p e) ∧
    TraceInitialized (RISCV64.DecodeReadable c) (fun q => q ∈ prior) es := by
  induction es generalizing prior with
  | nil => exact ⟨by simp,trivial⟩
  | cons e es ih =>
    have shape : decodeRawShape e = true ∧ es.all decodeRawShape = true := by simpa only [List.all_cons,Bool.and_eq_true] using actual
    obtain ⟨first,ready,rest⟩ := decode_pop_rights e _ rights
    obtain ⟨grants,safe⟩ := ih _ shape.2 rest
    refine ⟨fun q h => ?_,ready,safe.mono (fun _ h => (List.mem_append.mp h).symm)⟩
    rcases List.mem_cons.mp h with rfl|after
    · exact decode_raw_event_grant entry q shape.1 first
    · exact grants q after

end Rlp.X86_64
