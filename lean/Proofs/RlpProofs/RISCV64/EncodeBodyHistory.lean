import RlpProofs.RISCV64.EncodeRecordHistory
import RlpProofs.RISCV64.EncodePrefixTrace
import RlpProofs.RISCV64.EncodeCopyTrace

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Rlp.Baseline (Placement)
open Rlp.Layout (Call)

def EncodeReadable (c : Call) (p : Placement) (a : Addr) : Prop :=
  c.inputReadable a ∨ c.headerReadable a ∨ p.callerLink.Contains a ∨ encodeKnownScratch c a

theorem encoder_bare_sites_no_reads (sites : List Nat) :
    ∀ site ∈ bareSites sites, site.reads = [] := by
  intro site member
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  rfl

private theorem encoder_copy_reads (source dest : Addr) (n : Nat) :
    ∀ site ∈ encodeCopyTraceSites source dest n, ∀ a ∈ site.reads,
      ∃ i < n, a = source + BitVec.ofNat 64 i := by
  induction n generalizing source dest with
  | zero => intro site none; cases none
  | succ n ih =>
    intro site member a read
    simp only [encodeCopyTraceSites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with ((rfl | rfl) | bare) | later
    · have zero : a = source := by
        obtain ⟨i,inside,eq⟩ := List.mem_map.mp read
        have only : i = 0 := by have h := List.mem_range.mp inside; omega
        subst i
        simpa using eq.symm
      exact ⟨0,by omega,by simpa using zero⟩
    · cases read
    · rw [encoder_bare_sites_no_reads _ _ bare] at read
      cases read
    · obtain ⟨i,inside,eq⟩ := ih (source + 1#64) (dest + 1#64) site later a read
      exact ⟨i+1,by omega,eq.trans (encoder_byte_offset_succ _ _)⟩

theorem encode_copy_finish_history (n : Nat) (s : CPU) {base : Addr} {c : Call} {p : Placement}
    (fits : n < 2^64) (length : s.reg 14#5 = BitVec.ofNat 64 n)
    (pc : s.pc = Routine.encode.address base + 0xca#64)
    (read : ∀ i < n, EncodeReadable c p (s.reg 15#5 + BitVec.ofNat 64 i)) :
    EncoderReads c p (encodeKnownScratch c) (encodeCopyFinishTrace n s) := by
  apply EncoderReads.from_blocks (encode_copy_finish_trace n s fits length pc)
  intro site member a lane
  unfold encodeCopyFinishEvents at member
  rcases List.mem_append.mp member with earlier | later
  · rw [encoder_bare_sites_no_reads _ _ earlier] at lane
    cases lane
  · split at later
    · cases later
    · rcases List.mem_append.mp later with passing | closing
      · obtain ⟨i,inside,eq⟩ := encoder_copy_reads _ _ _ site passing a lane
        rw [eq]
        exact read i inside
      · rw [encoder_bare_sites_no_reads _ _ closing] at lane
        cases lane

theorem EncodeShortPrefix.history (mode : EncodeShortPrefix) (s : CPU) {base : Addr}
    {c : Call} {p : Placement} {known : Addr → Prop}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 mode.offset) :
    EncoderReads c p known (positionRows s mode.sites) := by
  apply EncoderReads.from_blocks (mode.trace s pc)
  intro site seen a reads
  simp only [EncodeShortPrefix.traceSites,List.mem_append,List.mem_singleton] at seen
  rcases seen with (head | rfl) | tail
  · rw [encoder_bare_sites_no_reads _ _ head] at reads
    cases reads
  · cases reads
  · rw [encoder_bare_sites_no_reads _ _ tail] at reads
    cases reads

theorem encode_singleton_history (s : CPU) {base : Addr} {c : Call} {p : Placement}
    (pc : s.pc = Routine.encode.address base + 0x76#64)
    (may : EncodeReadable c p (s.reg 15#5)) :
    EncoderReads c p (encodeKnownScratch c) (positionRows s encodeSingletonCheck) := by
  apply EncoderReads.from_blocks (encode_singleton_check_trace s pc)
  intro site seen a reads
  simp only [encoderSingletonCheckSites,List.mem_append,List.mem_singleton] at seen
  rcases seen with rfl | pureSites
  · obtain ⟨i,inside,eq⟩ := List.mem_map.mp reads
    have zero : i = 0 := by have h := List.mem_range.mp inside; omega
    subst i
    have eq_a : a = s.reg 15#5 := by simpa using eq.symm
    rwa [eq_a]
  · rw [encoder_bare_sites_no_reads _ _ pureSites] at reads
    cases reads

#print axioms encode_copy_finish_history
#print axioms EncodeShortPrefix.history
#print axioms encode_singleton_history

end Rlp.RISCV64
