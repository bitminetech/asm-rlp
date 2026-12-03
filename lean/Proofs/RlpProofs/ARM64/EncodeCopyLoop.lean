import RlpProofs.ARM64.EncodeCopyIteration

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)

private theorem CopyLoan.pc {P : Addr → Prop} {src dst : Region} {i j n : Nat} {s : Arm64.State}
    (loan : CopyLoan P src dst i j n s) (new : Addr) :
    CopyLoan P src dst i j n (s.setPC new) := by
  exact ⟨loan.validSource, loan.validDestination, loan.separate, loan.sourceRoom, loan.destRoom,
    loan.countFits, loan.sourceArg, loan.destArg, loan.counter, loan.readable, loan.writable, loan.sourceLoan,
    loan.destLoan⟩

private theorem CopyLoan.apart {P : Addr → Prop} {src dst : Region} {i j n : Nat} {s : Arm64.State}
    (loan : CopyLoan P src dst i j n s) {x y : Nat} (hx : x < n) (hy : y < n) :
    s.readReg64 .x3 + BitVec.ofNat 64 x ≠ s.readReg64 .x11 + BitVec.ofNat 64 y := by
  rw [loan.sourceArg, loan.destArg, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro equal
  have source : src.Contains (src.base + BitVec.ofNat 64 (i+x)) :=
    caller_region_contains_offset src loan.validSource _ (by have := loan.sourceRoom; omega)
  have dest : dst.Contains (dst.base + BitVec.ofNat 64 (j+y)) :=
    caller_region_contains_offset dst loan.validDestination _ (by have := loan.destRoom; omega)
  exact loan.separate _ ⟨dest, equal ▸ source⟩

private theorem copy_loop_setpc (s : Arm64.State) (pc : Addr) :
    CopyKeepsLoop s (s.setPC pc) := copy_loop_pc_kept s pc

private theorem copy_loop_compare (s : Arm64.State) (pc : Addr) :
    CopyKeepsLoop s ((comparedState s 4 (.imm 8)).setPC pc) :=
  (copy_loop_flags_kept s _).trans (copy_loop_pc_kept _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- Each byte-tail visit copies one byte and decreases the machine counter,
or goes directly to the next record if the counter is zero. -/
theorem encode_copy_byte_loop {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {src dst : Region} {i j n : Nat} (loan : CopyLoan P src dst i j n s)
    (pc : s.pc = base + 0x48c#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    ∃ final trace, ProtectedPrefix P base ret s trace final ∧ trace.length ≤ 5*n+1 ∧
      final.pc = base + 0x4fc#64 ∧ final.status = .Running ∧
      (program base).CodeLoaded final.mem ∧
      CopyLoan P src dst (i+n) (j+n) 0 final ∧
      CopyRange s.mem final.mem (s.readReg64 .x3) (s.readReg64 .x11) n ∧
      nonvolatile final = nonvolatile s ∧ final.sp = s.sp ∧ final.vregs = s.vregs ∧ CopyKeepsLoop s final ∧
      (∀ addr n, final.mem.canWrite addr n = s.mem.canWrite addr n) ∧
      (∀ addr n, s.mem.canRead addr n = true → final.mem.canRead addr n = true) ∧
      trace = encodeCopyTailEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n := by
  induction n generalizing s i j with
  | zero =>
    let final := s.setPC (base + 0x4fc#64)
    have yes : s.readReg64 .x4 = 0#64 := loan.counter
    have path := encode_copy_tail_check (ret := ret) pc loaded running code
    rw [if_pos yes] at path
    exact ⟨final, _, path, by simp, rfl, running, loaded, by simpa using loan.pc (base + 0x4fc#64),
      CopyRange.empty _ _ _, by cases s; rfl, rfl, rfl, copy_loop_setpc s _, (fun _ _ => rfl), (fun _ _ read => read), by simp only [encodeCopyTailEvents, pc]⟩
  | succ n ih =>
    let first := s.setPC (base + 0x490#64)
    have nz : s.readReg64 .x4 ≠ 0#64 := by
      rw [loan.counter]
      intro equal
      have actual := congrArg BitVec.toNat equal
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt loan.countFits] at actual
      exact Nat.succ_ne_zero n actual
    have path := encode_copy_tail_check (ret := ret) pc loaded running code
    rw [if_neg nz] at path
    have ready : CopyLoan P src dst i j (n+1) first := loan.pc (base + 0x490#64)
    obtain ⟨after, pair, processing, count, next, alive, mapped, remaining, copied, regs, sp, vectors, bodyKeeps, bodyWrite, bodyRead, bodyEvents⟩ :=
      EncodeCopyWidth.byte.copy_iteration (ret := ret) ready (by change 1 ≤ n+1; omega)
        (by rfl) loaded running code
    have again : CopyLoan P src dst (i+1) (j+1) n after := by
      simpa [EncodeCopyWidth.size, Arm64.MemWidth.bytes] using remaining
    obtain ⟨final, tail, more, steps, done, live, finalLoaded, cursor, result, saved, stack, simd, tailKeeps, tailWrite, tailRead, tailEvents⟩ :=
      ih again next mapped alive
    have source : after.readReg64 .x3 = s.readReg64 .x3 + 1#64 := by
      rw [again.sourceArg, loan.sourceArg, BitVec.ofNat_add, BitVec.add_assoc]
    have destination : after.readReg64 .x11 = s.readReg64 .x11 + 1#64 := by
      rw [again.destArg, loan.destArg, BitVec.ofNat_add, BitVec.add_assoc]
    have shifted : CopyRange after.mem final.mem (s.readReg64 .x3 + 1#64) (s.readReg64 .x11 + 1#64) n := by
      rw [source, destination] at result
      exact result
    have physical : CopyRange s.mem final.mem (s.readReg64 .x3) (s.readReg64 .x11) (1+n) :=
      CopyRange.append copied shifted (by have := loan.countFits; omega)
        (fun i j inSource inDest => loan.apart (by omega) (by omega))
    have positions : CopyLoan P src dst (i+(n+1)) (j+(n+1)) 0 final := by
      simpa only [show i+1+n = i+(n+1) by omega, show j+1+n = j+(n+1) by omega] using cursor
    refine ⟨final, _, (path.append processing).append more, ?_, done, live, finalLoaded, positions,
      by simpa only [Nat.add_comm] using physical, saved.trans (regs.trans (by cases s; rfl)),
      stack.trans sp, simd.trans vectors, ((copy_loop_setpc s _).trans bodyKeeps).trans tailKeeps,
      (fun a n => (tailWrite a n).trans (bodyWrite a n)),
      (fun a n r => tailRead a n (bodyRead a n r)), ?_⟩
    · simp only [List.length_append, List.length_singleton, count]
      omega
    · rw [bodyEvents, tailEvents, source, destination, pc, sp, encodeCopyTailEvents]
      rfl

private theorem CopyLoan.compare {P : Addr → Prop} {src dst : Region} {i j n : Nat} {s : Arm64.State}
    (loan : CopyLoan P src dst i j n s) (new : Addr) :
    CopyLoan P src dst i j n ((comparedState s 4 (.imm 8)).setPC new) := by
  exact ⟨loan.validSource, loan.validDestination, loan.separate, loan.sourceRoom, loan.destRoom,
    loan.countFits, loan.sourceArg, loan.destArg, loan.counter, loan.readable, loan.writable, loan.sourceLoan,
    loan.destLoan⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- The word phase copies full words and passes the last fewer than eight
bytes to the actual byte-tail loop. -/
theorem encode_copy_loop {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {src dst : Region} {i j n : Nat} (loan : CopyLoan P src dst i j n s)
    (pc : s.pc = base + 0x474#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    ∃ final trace, ProtectedPrefix P base ret s trace final ∧ trace.length ≤ 5*n+3 ∧
      final.pc = base + 0x4fc#64 ∧ final.status = .Running ∧
      (program base).CodeLoaded final.mem ∧
      CopyLoan P src dst (i+n) (j+n) 0 final ∧
      CopyRange s.mem final.mem (s.readReg64 .x3) (s.readReg64 .x11) n ∧
      nonvolatile final = nonvolatile s ∧ final.sp = s.sp ∧ final.vregs = s.vregs ∧ CopyKeepsLoop s final ∧
      (∀ addr n, final.mem.canWrite addr n = s.mem.canWrite addr n) ∧
      (∀ addr n, s.mem.canRead addr n = true → final.mem.canRead addr n = true) ∧
      trace = encodeCopyEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n := by
  induction n using Nat.strong_induction_on generalizing s i j with
  | h n ih =>
    have length : (s.readReg64 .x4).toNat = n := by
      rw [loan.counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt loan.countFits]
    have path := encode_copy_word_check (ret := ret) pc loaded running code
    rw [length] at path
    by_cases tail : n < 8
    · rw [if_pos tail] at path
      let next := (comparedState s 4 (.imm 8)).setPC (base + 0x48c#64)
      obtain ⟨final, later, copies, steps, done, live, finalCode, cursor, result, saved, stack, simd, tailKeeps, tailWrite, tailRead, tailEvents⟩ :=
        encode_copy_byte_loop (s := next) (loan.compare _)
          (by rfl) loaded running code
      refine ⟨final, _, path.append copies, by simp; omega, done, live, finalCode, cursor, result,
        saved.trans (by cases s; rfl), stack, simd, (copy_loop_compare s _).trans tailKeeps, tailWrite, tailRead, ?_⟩
      rw [tailEvents, pc, encodeCopyEvents, if_pos tail]
      simp only [BitVec.add_assoc] <;> rfl
    · rw [if_neg tail] at path
      let next := (comparedState s 4 (.imm 8)).setPC (base + 0x47c#64)
      obtain ⟨after, body, first, steps, pcAfter, live, mapped, remaining, copied, regs, sp, vectors, bodyKeeps, bodyWrite, bodyRead, bodyEvents⟩ :=
        EncodeCopyWidth.word.copy_iteration (s := next) (loan.compare _)
          (by change 8 ≤ n; omega) (by rfl) loaded running code
      have again : CopyLoan P src dst (i+8) (j+8) (n-8) after := by
        simpa [EncodeCopyWidth.size, Arm64.MemWidth.bytes] using remaining
      obtain ⟨final, later, more, count, done, finalLive, finalCode, cursor, result, saved, stack, simd, tailKeeps, tailWrite, tailRead, tailEvents⟩ :=
        ih (n-8) (by omega) again pcAfter mapped live
      have source : after.readReg64 .x3 = s.readReg64 .x3 + 8#64 := by
        rw [again.sourceArg, loan.sourceArg, BitVec.ofNat_add, BitVec.add_assoc]
      have destination : after.readReg64 .x11 = s.readReg64 .x11 + 8#64 := by
        rw [again.destArg, loan.destArg, BitVec.ofNat_add, BitVec.add_assoc]
      have shifted : CopyRange after.mem final.mem (s.readReg64 .x3 + 8#64) (s.readReg64 .x11 + 8#64) (n-8) := by
        rw [source, destination] at result
        exact result
      have physical : CopyRange s.mem final.mem (s.readReg64 .x3) (s.readReg64 .x11) (8+(n-8)) :=
        CopyRange.append copied shifted (by have := loan.countFits; omega)
          (fun x y source destination => loan.apart (by omega) (by omega))
      have positions : CopyLoan P src dst (i+n) (j+n) 0 final := by
        simpa only [show i+8+(n-8) = i+n by omega, show j+8+(n-8) = j+n by omega] using cursor
      refine ⟨final, _, (path.append first).append more, ?_, done, finalLive, finalCode, positions,
        by simpa only [show 8+(n-8) = n by omega] using physical,
        saved.trans (regs.trans (by cases s; rfl)), stack.trans sp, simd.trans vectors, ((copy_loop_compare s _).trans bodyKeeps).trans tailKeeps,
        (fun a n => (tailWrite a n).trans (bodyWrite a n)),
        (fun a n r => tailRead a n (bodyRead a n r)), ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, steps]
        omega
      · rw [bodyEvents, tailEvents, source, destination, pc, sp]
        conv_rhs => rw [encodeCopyEvents]
        rw [if_neg tail, List.append_assoc]
        simp only [BitVec.add_assoc] <;> rfl

end Rlp.ARM64
