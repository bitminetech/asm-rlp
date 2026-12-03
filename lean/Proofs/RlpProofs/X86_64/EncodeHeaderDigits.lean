import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeEmitByte
import EthLib.Base.Proofs.ByteOrder

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference

inductive HeaderDigitRoute where
  | bytes | list

def HeaderDigitRoute.start : HeaderDigitRoute → Nat
  | .bytes => 0x492
  | .list => 0x536

def HeaderDigitRoute.source : HeaderDigitRoute → GPR
  | .bytes => .r9
  | .list => .r8

def headerDigitShape (route : HeaderDigitRoute) (base dest value : Val) (count : Nat) : List Event :=
  [traceMark base route.start 4, traceMark base (route.start+4) 3,
   traceMark base (route.start+7) 3 [] [value, Value.trunc .b (BitVec.ofNat 64 (8*(count-1)))],
   traceMark base (route.start+10) 3 [⟨.write,dest,1⟩],
   traceMark base (route.start+13) 3, traceMark base (route.start+16) 3, traceMark base (route.start+19) 2]

def headerDigitsShape (route : HeaderDigitRoute) (base dest value : Val) : Nat → List Event
  | 0 => []
  | n+1 => headerDigitShape route base dest value (n+1) ++ headerDigitsShape route base (dest+1) value n

private def digitBack : Val := BitVec.ofInt 64 (-21)

set_option maxRecDepth 12000 in
private theorem digit_loop_code (route : HeaderDigitRoute) :
    imageDecode route.start = some (.binary .sub .q (.reg .rcx) (.imm 8), 4) ∧
    imageDecode (route.start + 4) = some (.move .q (.reg .rax) (.reg route.source), 3) ∧
    imageDecode (route.start + 7) = some (.shift .shr .q (.reg .rax) .cl, 3) ∧
    imageDecode (route.start + 10) = some (.move .b (.mem encodedByteAddress) (.reg .rax), 3) ∧
    imageDecode (route.start + 13) = some (.count true .q (.reg .r14), 3) ∧
    imageDecode (route.start + 16) = some (.binary .test .q (.reg .rcx) (.reg .rcx), 3) ∧
    imageDecode (route.start + 19) = some (.branch .ne digitBack, 2) ∧
    BitVec.ofNat 64 (route.start + 19 + 2) + digitBack = BitVec.ofNat 64 route.start := by
  cases route <;> decide +kernel

private theorem word_low_shifted (v : Val) (count : Nat) :
    ((v >>> (8 * count)).setWidth 8) = BitVec.ofNat 8 (v.toNat / 256 ^ count) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  change v.toNat / 2 ^ (8 * count) % 2^8 = v.toNat / (2^8)^count % 2^8
  rw [Nat.pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- One native long-prefix digit is the next big-endian byte of the live
payload length. The backward branch is taken exactly while further digits
remain. -/
theorem encode_header_digit
    (route : HeaderDigitRoute) {code : Region} {state : Cpu} {allowed : Access → Bool}
    {fuel tick count : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + BitVec.ofNat 64 route.start) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid) (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (positive : 0 < count) (bounded : count ≤ 8)
    (counter : state.regs.get .rcx = BitVec.ofNat 64 (8 * count))
    (safe : canonical (code.base + BitVec.ofNat 64 route.start) = true)
    (fetch : ∀ row ∈ [(route.start, 4), (route.start + 4, 3), (route.start + 7, 3),
      (route.start + 10, 3), (route.start + 13, 3), (route.start + 16, 3), (route.start + 19, 2)],
      allowed ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 1⟩ = true)
    (outside : ¬ code.Contains (state.regs.get .r14))
    (continues : ∀ next, next.rip = code.base + BitVec.ofNat 64
      (if count = 1 then route.start + 21 else route.start) →
      next.ms = none → ImageLoaded code.base next.mem →
      next.regs.get .rcx = BitVec.ofNat 64 (8 * (count - 1)) →
      next.regs.get .r14 = state.regs.get .r14 + 1 →
      (∀ r, r ≠ .rcx → r ≠ .rax → r ≠ .r14 → next.regs.get r = state.regs.get r) →
      next.mem = state.mem.write (state.regs.get .r14)
        (BitVec.ofNat 8 ((state.regs.get route.source).toNat / 256 ^ (count - 1))) →
      next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 7) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 7 ∧
      head = (headerDigitShape route code.base (state.regs.get .r14) (state.regs.get route.source) count).map
        (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base allowed sequential (fuel + 7) 0
      tick state = some (out, head ++ tail) ∧ post out tail := by
  let sub := immediateState code.base (route.start + 4) .sub .rcx 8 state
  let moved := linkedRegMove code.base (route.start + 7) .rax route.source sub
  let shifted := shiftedCl code.base (route.start + 10) moved
  have small : 8 * (count - 1) < 64 := by omega
  have srcNot : route.source ≠ .rcx := by cases route <;> decide
  have cRemain : sub.regs.get .rcx = BitVec.ofNat 64 (8 * (count - 1)) := by
    simp only [sub, immediateState, ImmediateOp.regs, Regs.get_set_same, counter]
    have n : 8 * count = (8 * (count - 1)) + 8 := by omega
    rw [n, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have cMove : moved.regs.get .rcx = BitVec.ofNat 64 (8 * (count - 1)) := by
    simp [moved, linkedRegMove, Regs.get_set_ne, cRemain]
  have cl : Flags.shiftCount .q ((moved.getReg .b .rcx).setWidth 8) = 8 * (count - 1) := by
    have value : (moved.regs.get .rcx).toNat = 8 * (count - 1) := by
      rw [cMove, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (count - 1) < 2^64)]
    rw [cl_count_of_small moved (value ▸ small), value]
  have source : moved.regs.get .rax = state.regs.get route.source := by
    simp [moved, sub, linkedRegMove, immediateState, ImmediateOp.regs, Regs.get_set_same, Regs.get_set_ne, srcNot.symm]
  have shiftedRAX : shifted.regs.get .rax = (state.regs.get route.source) >>> (8 * (count - 1)) := by
    unfold shifted shiftedCl
    rw [cl]
    by_cases zero : 8 * (count - 1) = 0
    · simp [zero, source]
    · simp [zero, shiftedReg, Regs.get_set_same, source]
  have nextPC : shifted.rip = code.base + BitVec.ofNat 64 (route.start + 10) := by
    simp only [shifted, shiftedCl]
    split <;> rfl
  have shiftedMem : shifted.mem = state.mem := by
    simp only [shifted, shiftedCl]; split <;> rfl
  have shiftedLive : shifted.ms = none := by
    simp only [shifted, shiftedCl]; split <;> exact live
  have shiftedKeep (r : GPR) (rcx : r ≠ .rcx) (rax : r ≠ .rax) :
      shifted.regs.get r = state.regs.get r := by
    simp only [shifted, shiftedCl]
    split <;>
      simp [shiftedReg, moved, linkedRegMove, sub, immediateState, ImmediateOp.regs, Regs.get_set_ne, rcx.symm, rax.symm]
  have shiftedRCX : shifted.regs.get .rcx = BitVec.ofNat 64 (8 * (count - 1)) := by
    simp only [shifted, shiftedCl]
    split <;> simp [shiftedReg, Regs.get_set_ne, cMove]
  have shiftedDF : shifted.flags.df = state.flags.df := by
    simp only [shifted, shiftedCl]
    split
    · rfl
    · unfold shiftedReg Flags.shiftFlags
      rfl
  have outPtr := shiftedKeep .r14 (by decide) (by decide)
  obtain ⟨dec, mov, shr, store, inc, test, jcc, jumpDelta⟩ := digit_loop_code route
  have a := linked_imm (op := .sub) dec pc image live (pc.symm ▸ fetch (route.start, 4) (by simp))
  have b := linked_move_reg mov (state := sub) rfl image live (fetch (route.start + 4, 3) (by simp))
  have c := linked_shr_cl shr (state := moved) (by
    simp [moved, linkedRegMove, Nat.add_assoc]) image live (by
      simp [moved, linkedRegMove, Nat.add_assoc]
      exact fetch (route.start + 7, 3) (by simp))
  let stored : Cpu := { shifted with
    mem := shifted.mem.write (shifted.regs.get .r14) ((shifted.regs.get .rax).setWidth 8)
    rip := code.base + BitVec.ofNat 64 (route.start + 10 + 3)}
  have shiftedImage : ImageLoaded code.base shifted.mem := shiftedMem.symm ▸ image
  obtain ⟨d, liveCode⟩ := encoder_byte_store store nextPC shiftedLive shiftedImage valid codeFits
    (nextPC.symm ▸ fetch (route.start + 10, 3) (by simp)) (outPtr.symm ▸ write) (outPtr.symm ▸ outside)
  let advanced := countState code.base (route.start + 16) true .r14 stored
  have e := linked_count inc (state := stored) (by simp [stored, Nat.add_assoc]) liveCode shiftedLive (by
    simp [stored, Nat.add_assoc]
    exact fetch (route.start + 13, 3) (by simp))
  let tested := testedReg code.base (route.start + 19) .rcx advanced
  have f := linked_test_reg test (state := advanced) rfl liveCode shiftedLive (fetch (route.start + 16, 3) (by simp))
  have nc : advanced.regs.get .rcx = BitVec.ofNat 64 (8 * (count - 1)) := by
    simp [advanced, countState, stored, Regs.get_set_ne, shiftedRCX]
  let taken := decide (count ≠ 1)
  have nonzero : Cc.ne.eval tested.flags = taken := by
    rw [tested_reg_ne, nc]
    have eq : (BitVec.ofNat 64 (8 * (count - 1)) = 0#64) ↔ count = 1 := by
      constructor
      · intro zero
        have n := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (count - 1) < 2^64)] at n
        change 8 * (count - 1) = 0 at n
        omega
      · intro n
        subst count
        rfl
    simp [taken, eq]
  let next := linkedBranchResult code.base (route.start + 21) route.start taken tested
  have g := linked_branch jcc (state := tested) rfl liveCode shiftedLive nonzero jumpDelta
    (fun _ => safe) (fetch (route.start + 19, 2) (by simp))
  have targets : next.rip = code.base + BitVec.ofNat 64 (if count = 1 then route.start + 21 else route.start) := by
    simp [next, linkedBranchResult, taken]
  obtain ⟨out, tail, run, fields⟩ := continues next targets shiftedLive liveCode nc
    (by simp [next, linkedBranchResult, tested, testedReg, advanced, countState, stored, Regs.get_set_same, outPtr])
    (by
      intro r rcx rax dst
      have keep := shiftedKeep r rcx rax
      simp [next, linkedBranchResult, tested, testedReg, advanced, countState, stored, Regs.get_set_ne, dst.symm, keep])
    (by
      change stored.mem = _
      simp only [stored, shiftedMem, shiftedRAX, outPtr]
      exact congrArg (state.mem.write (state.regs.get .r14)) (word_low_shifted _ _))
    (by exact shiftedDF)
  refine ⟨out, [observation (.binary .sub .q (.reg .rcx) (.imm 8)) 4 state,
      observation (.move .q (.reg .rax) (.reg route.source)) 3 sub,
      observation (.shift .shr .q (.reg .rax) .cl) 3 moved,
      observation (.move .b (.mem encodedByteAddress) (.reg .rax)) 3 shifted,
      observation (.count true .q (.reg .r14)) 3 stored,
      observation (.binary .test .q (.reg .rcx) (.reg .rcx)) 3 advanced,
      observation (.branch .ne digitBack) 2 tested], tail, rfl, ?_,
    runUntilReturn_prepend a (.inl (by intro eq; cases eq))
      (runUntilReturn_prepend b (.inl (by intro eq; cases eq))
        (runUntilReturn_prepend c (.inl (by intro eq; cases eq))
          (runUntilReturn_prepend d (.inl (by intro eq; cases eq))
            (runUntilReturn_prepend e (.inl (by intro eq; cases eq))
              (runUntilReturn_prepend f (.inl (by intro eq; cases eq))
                (runUntilReturn_prepend g (.inl (by intro eq; cases eq)) run)))))), fields⟩

  have movedPC : moved.rip = code.base + BitVec.ofNat 64 (route.start+7) := by
    simp [moved, linkedRegMove, Nat.add_assoc]
  have storeAddr : ∀ n, encodedByteAddress.addr shifted n = state.regs.get .r14 := by
    intro n
    simp [encodedByteAddress, Ea.addr, Ea.offset, Cpu.getReg, outPtr]
  have getA : moved.readOperand .q moved.rip (.reg .rax) = state.regs.get route.source := by
    simp [Cpu.readOperand, Cpu.getReg, Value.trunc_q, source]
  have readA (n : Val) : moved.readOperand .q n (.reg .rax) = state.regs.get route.source := getA
  have readCL : moved.getReg .b .rcx = Value.trunc .b (BitVec.ofNat 64 (8*(count-1))) := by
    simp [Cpu.getReg, cMove]
  have movedSP : moved.regs.get .rsp = state.regs.get .rsp := by
    simp [moved, linkedRegMove, sub, immediateState, ImmediateOp.regs, Regs.get_set_ne]
  have keepSP := shiftedKeep .rsp (by decide) (by decide)
  simp only [headerDigitShape, List.map_cons, List.map_nil, List.cons.injEq, traceMark, stackEvent,
    observation, measure_binary_imm, measure_move_regs, measure_shift_accesses, copy_store_accesses,
    measure_count_accesses, measure_binary_regs, measure_branch_accesses, pc, readA, readCL,
    movedPC, movedSP, nextPC, storeAddr, keepSP]
  simp [sub, immediateState, ImmediateOp.regs, Regs.get_set_ne, stored, advanced, countState,
    tested, testedReg, keepSP, Nat.add_assoc, Size.bytes]

end Rlp.X86_64
