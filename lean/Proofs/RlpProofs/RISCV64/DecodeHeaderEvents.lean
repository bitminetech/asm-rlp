import RlpProofs.RISCV64.DecodeHeaderFrame
import RlpProofs.RISCV64.DecodeLengthDigits

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Rlp.Baseline (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def decodeHeaderSite (source : Addr) (pos off : Nat) : MeasureEventSite :=
  if off = 0x34 then readSite off (source+BitVec.ofNat 64 pos) 1
  else if off = 0x7a ∨ off = 0xd2 then readSite off (source+BitVec.ofNat 64 (pos+1)) 1
  else ⟨off,[],[]⟩

def headerFixedEvents (base source : Addr) (pos : Nat) (parts : List DecodePart) : List Event :=
  parts.flatMap (fun p => p.rows.map fun row =>
    (decodeHeaderSite source pos row.1).atBase (Routine.decode.address base))

private theorem fixed_part_events (p : DecodePart) (s : CPU) {base source : Addr} {pos : Nat}
    (header : p.isHeader = true) (fixed : p ≠ .lengthDigit) (pc : s.pc = decodeAt base p.offset)
    (data : s.reg 12#5 = source) (cursor : s.reg 17#5 = BitVec.ofNat 64 pos) :
    (p.summary s).sites.map (MeasureEventSite.atBase s.pc) = headerFixedEvents base source pos [p] := by
  cases p <;> first
    | contradiction
    | simp [headerFixedEvents,decodeHeaderSite,MeasureEventSite.atBase,DecodePart.rows,DecodePart.instructions,
        DecodeBlock.sites,Crypto.HMACSHA256.RISCV64.Op.width,DecodePart.summary,pc,decodeAt,DecodePart.offset,
        data,cursor,readSite,BitVec.ofNat_add,BitVec.add_assoc]

def FixedHeaderParts (parts : List DecodePart) : Prop := ∀ p ∈ parts, p.isHeader = true ∧ p ≠ .lengthDigit

theorem decode_fixed_header_events {s : CPU} {base source : Addr} {pos : Nat} {parts : List DecodePart}
    (fixed : FixedHeaderParts parts) (ready : DecodeWalkReady base s parts)
    (data : s.reg 12#5 = source) (cursor : s.reg 17#5 = BitVec.ofNat 64 pos) :
    decodeSites s parts = headerFixedEvents base source pos parts := by
  induction parts generalizing s with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨h,d⟩ := fixed _ List.mem_cons_self
    have F := p.header_frame s h
    rw [decodeSites,fixed_part_events p s h d ready.1 data cursor,
      ih (fun q m => fixed q (List.mem_cons_of_mem _ m)) ready.2
        ((F.registers 12#5 (by unfold DecodeHeaderSaved; decide)).trans data) ((F.registers 17#5 (by unfold DecodeHeaderSaved; decide)).trans cursor)]
    simp [headerFixedEvents]

theorem decode_sites_append (s : CPU) (a b : List DecodePart) :
    decodeSites s (a ++ b) = decodeSites s a ++ decodeSites (decodeWalk s a) b := by
  induction a generalizing s with
  | nil => simp [decodeSites,decodeWalk]
  | cons p tail ih => simp [decodeSites,decodeWalk,ih,List.append_assoc]

theorem DecodeWalkReady.split {base s a b} (h : DecodeWalkReady base s (a ++ b)) :
    DecodeWalkReady base s a ∧ DecodeWalkReady base (decodeWalk s a) b := by
  induction a generalizing s with
  | nil => exact ⟨trivial,h⟩
  | cons p tail ih =>
    obtain ⟨pre,post⟩ := ih h.2
    exact ⟨⟨h.1,pre⟩,post⟩

/-- The wire cursor controls every header read outside the digit loop. The
only such reads are the tag, the singleton check and the leading-length check. -/
theorem decode_header_site_grants {off pos : Nat} {source : Addr} (a : Addr)
    (h : a ∈ (decodeHeaderSite source pos off).reads) :
    (off = 0x34 ∧ a = source+BitVec.ofNat 64 pos) ∨
      ((off = 0x7a ∨ off = 0xd2) ∧ a = source+BitVec.ofNat 64 (pos+1)) := by
  unfold decodeHeaderSite at h
  split at h
  next tag => exact .inl ⟨tag,by simpa [readSite,addressSpan] using h⟩
  next =>
    split at h
    next payload => exact .inr ⟨payload,by simpa [readSite,addressSpan] using h⟩
    next => contradiction

end Rlp.RISCV64
