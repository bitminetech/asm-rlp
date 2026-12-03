import RlpProofs.RISCV64.EncodeCopyFinish
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Baseline (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 850000

def encodeCopyTraceSites (src dst : Addr) : Nat → List MeasureEventSite
  | 0 => []
  | n + 1 => [readSite 0xcc src 1, ⟨0xd0,[],addressSpan dst 1⟩] ++
      bareSites [0xd4,0xd6,0xd8,0xda] ++ encodeCopyTraceSites (src + 1#64) (dst + 1#64) n

theorem encode_copy_unit_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xcc#64) :
    blockObservations (positionRows s encodeCopyUnit) =
      (encodeCopyTraceSites (s.reg 15#5) (s.reg 10#5) 1).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations, encodeCopyTraceSites, positionRows, encodeCopyUnit,
    stripEvent, observation, MeasureEventSite.atBase,bareSites, readSite, Op.accesses,
    Op.step, Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc,BitVec.add_assoc]
  all_goals simp [CPU.reg,Crypto.RISCV64.Width.bytes]

theorem encode_copy_loop_trace (n : Nat) (s : CPU) {base : Addr}
    (fits : n < 2^64) (count : s.reg 14#5 = BitVec.ofNat 64 n)
    (pc : s.pc = Routine.encode.address base + 0xcc#64) :
    blockObservations (encodeCopyRows n s) =
      (encodeCopyTraceSites (s.reg 15#5) (s.reg 10#5) n).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let next := runEncodeCopyUnit s
    obtain ⟨nextPC,dest,left,source,_⟩ := encode_copy_unit_effect s
    have head := encode_copy_unit_trace s pc
    have recurse : blockObservations (encodeCopyRows n next) =
        (encodeCopyTraceSites (s.reg 15#5 + 1#64) (s.reg 10#5 + 1#64) n).map
          (MeasureEventSite.atBase (Routine.encode.address base)) := by
      by_cases empty : n = 0
      · subst n
        rfl
      · have other : s.reg 14#5 ≠ 1#64 := by
          intro one
          have eq := congrArg BitVec.toNat (count.symm.trans one)
          change (n + 1) % (2^64) = 1 at eq
          rw [Nat.mod_eq_of_lt fits] at eq
          omega
        have behind : next.reg 14#5 = BitVec.ofNat 64 n := by
          change (runEncodeCopyUnit s).reg 14#5 = _
          rw [left,count,BitVec.ofNat_add,BitVec.add_sub_cancel]
        have atCopy : next.pc = Routine.encode.address base + 0xcc#64 := by
          change (runEncodeCopyUnit s).pc = _
          rw [nextPC,if_neg other,BitVec.add_zero,pc]
        have actual := ih next (by omega) behind atCopy
        change blockObservations (encodeCopyRows n next) =
          (encodeCopyTraceSites (next.reg 15#5) (next.reg 10#5) n).map _ at actual
        rw [show next.reg 15#5 = _ from source,show next.reg 10#5 = _ from dest] at actual
        exact actual
    simp only [encodeCopyRows,blockObservations,List.map_append] at head recurse ⊢
    rw [head,recurse]
    simp only [encodeCopyTraceSites,List.map_append,List.append_nil,List.append_assoc]

def encodeCopyFinishEvents (src dst : Addr) (n : Nat) : List MeasureEventSite :=
  bareSites [0xca] ++ if n = 0 then []
    else encodeCopyTraceSites src dst n ++ bareSites [0xdc]

private theorem copy_guard_state (s : CPU) :
    let out := encodeCopyGuard.step s
    out.pc = s.pc + (if s.reg 14#5 = 0#64 then 110#64 else 2#64) ∧
      (∀ r, out.reg r = s.reg r) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [encodeCopyGuard,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.Branch.taken,zero]
  split <;> simp_all [CPU.advance,CPU.reg]

theorem encode_copy_finish_trace (n : Nat) (s : CPU) {base : Addr}
    (fits : n < 2^64) (count : s.reg 14#5 = BitVec.ofNat 64 n)
    (pc : s.pc = Routine.encode.address base + 0xca#64) :
    blockObservations (encodeCopyFinishTrace n s) =
      (encodeCopyFinishEvents (s.reg 15#5) (s.reg 10#5) n).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  let next := encodeCopyGuard.step s
  have first : blockObservations [(s,encodeCopyGuard)] =
      (bareSites [0xca]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
    simp [blockObservations,encodeCopyGuard,bareSites,observation,stripEvent,MeasureEventSite.atBase,
      Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]
  by_cases empty : n = 0
  · simpa only [encodeCopyFinishTrace,encodeCopyFinishEvents,if_pos empty,List.append_nil] using first
  have nonzero : s.reg 14#5 ≠ 0#64 := by
    intro word
    have numeric := congrArg BitVec.toNat (count.symm.trans word)
    change n % (2^64) = 0 at numeric
    rw [Nat.mod_eq_of_lt fits] at numeric
    exact empty numeric
  obtain ⟨guarded,keep⟩ := copy_guard_state s
  have beforeLoop : next.pc = Routine.encode.address base + 0xcc#64 := by
    change (encodeCopyGuard.step s).pc = _
    rw [guarded,if_neg nonzero,pc,BitVec.add_assoc] <;> rfl
  have argument : next.reg 14#5 = BitVec.ofNat 64 n := (keep _).trans count
  have center := encode_copy_loop_trace n next fits argument beforeLoop
  have endPC := (encode_copy_loop_control n next fits argument beforeLoop).2
  rw [if_neg empty] at endPC
  have last : blockObservations [(runEncodeCopy n next,encodeCopyJoin)] =
      (bareSites [0xdc]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
    simp [blockObservations,encodeCopyJoin,bareSites,observation,stripEvent,MeasureEventSite.atBase,
      Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,endPC]
  have fixedInputs : next.reg 15#5 = s.reg 15#5 := keep _
  have fixedOutput : next.reg 10#5 = s.reg 10#5 := keep _
  rw [fixedInputs,fixedOutput] at center
  simp only [encodeCopyFinishTrace,encodeCopyFinishEvents,if_neg empty,blockObservations,List.map_append]
    at first center last ⊢
  rw [first,center,last]

#print axioms encode_copy_loop_trace
#print axioms encode_copy_finish_trace

end Rlp.RISCV64
