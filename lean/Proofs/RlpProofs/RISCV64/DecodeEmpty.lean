import RlpProofs.RISCV64.IdlePrefix

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Access CPU Instruction)
open Crypto.RISCV64.SailPort
open Rlp.Baseline (Placement Event)
open Rlp.Reference

private abbrev scalar (i : Crypto.RISCV64.Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def decodeEmptyPrefix : List (Nat × Op) :=
  [ (0, scalar ⟨.load .double 12 10 8, 2⟩)
  , (2, scalar ⟨.add 12 12 10, 2⟩)
  , (4, scalar ⟨.load .double 5 10 16, 4⟩)
  , (8, scalar ⟨.branch .eq 5 0 0x1ae, 4⟩)
  , (0x1b6, scalar ⟨.addi 10 0 2, 2⟩) ]

private theorem decodeEmptyChecked :
    ∀ row ∈ decodeEmptyPrefix, Routine.decode.opAt row.1 = some row.2 ∧
      decide (row.2.flow 0 = .ret) = false := by
  have rows : decodeEmptyPrefix.all (fun row => decide
      (Routine.decode.opAt row.1 = some row.2 ∧ decide (row.2.flow 0 = .ret) = false)) = true := by decide +kernel
  intro row member
  exact of_decide_eq_true (List.all_eq_true.mp rows row member)

private theorem fetchAligned {a : Addr} {s : CPU} {n : Nat}
    (permit : (Access.fetch a n).permitted s.mem = true) : a.toNat % 2 = 0 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp permit).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem decode_empty_path (p : Placement) (s : CPU)
    (entry : s.pc = p.code.base)
    (fetchGrant : ∀ off n, (off, n) ∈ (decodeEmptyPrefix.map fun row => (row.1, row.2.width)) →
      (Access.fetch (s.pc + BitVec.ofNat 64 off) n).permitted s.mem = true)
    (returnGrant : (Access.fetch (s.pc + 0x1b8#64) 2).permitted s.mem = true)
    (offsetGrant : (Access.read (s.reg 10#5 + 8#64) .double).permitted s.mem = true)
    (countGrant : (Access.read (s.reg 10#5 + 16#64) .double).permitted s.mem = true)
    (empty : s.mem.read64 (s.reg 10#5 + 16#64) = 0#64)
    (link : s.reg 1#5 &&& ~~~(1#64) = p.returnAddress) :
    ∃ trace out, ReturnPath p (fun _ bytes => bytes) 0 s trace out ∧ trace.length = 6 ∧
      out.reg 10#5 = 2#64 ∧ out.mem = s.mem ∧
      (∀ event ∈ trace, ∀ a ∈ event.reads ++ event.writes,
        a ∈ addressSpan (s.reg 10#5 + 8#64) 8 ∨ a ∈ addressSpan (s.reg 10#5 + 16#64) 8) := by
  have g0 := fetchGrant 0 2 (by decide)
  simp only [BitVec.add_zero] at g0
  have g2 := fetchGrant 2 2 (by decide)
  have g4 := fetchGrant 4 4 (by decide)
  have g8 := fetchGrant 8 4 (by decide)
  have gExit := fetchGrant 0x1b6 2 (by decide)
  have aligned := fetchAligned g0
  have pos : s.pc = Routine.decode.address p.code.base := by
    simpa [Routine.address, Routine.offset, decodeOffset] using entry
  have ready : readySites .decode p s decodeEmptyPrefix := by
    simp only [readySites, decodeEmptyPrefix, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
    simp [← pos, BitVec.add_assoc, Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken,
      g0, g2, g4, g8, gExit, aligned, offsetGrant, countGrant, empty]
    omega
  let final := applySites s decodeEmptyPrefix
  have stats : final.pc = s.pc + 0x1b8#64 ∧ final.mem = s.mem ∧
      final.reg 10#5 = 2#64 ∧ final.reg 1#5 = s.reg 1#5 := by
    simp only [final, applySites, decodeEmptyPrefix, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
    simp [Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, empty, BitVec.add_assoc]
    simp [CPU.reg, CPU.put, CPU.advance]
  let ret := scalar ⟨.ret, 2⟩
  have permit : (Access.fetch final.pc 2).permitted final.mem = true := by simpa only [stats.1, stats.2.1] using returnGrant
  have retReady : Ready p.code.base final ret :=
    ⟨⟨.decode, 0x1b8, stats.1.trans (congrArg (· + 0x1b8#64) pos), by decide +kernel⟩,
      fetchAligned permit, by
        change ([Access.fetch final.pc 2].all (Access.permitted final.mem)) = true
        simp [permit]⟩
  have returned : atCallerReturn p ret (ret.step final) = true := by
    change (true && ((final.reg 1#5 &&& ~~~(1#64)) == p.returnAddress)) = true
    simpa [stats.2.2.2] using link
  have tail := ReturnPath.last (p := p) (advance := fun _ bytes => bytes) (tick := 5)
    (s := final) (op := ret) (by simpa only [resumeIdle] using retReady)
    (by simpa only [resumeIdle] using returned)
  have done := prefix_of_sites .decode p s 0 decodeEmptyPrefix decodeEmptyChecked ready (by
    simpa only [resumeIdle] using tail)
  refine ⟨_, _, done, rfl, stats.2.2.1, stats.2.1, ?_⟩
  simp [observeSites, decodeEmptyPrefix, ret, observation, Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.bytes]
  aesop

/-- The linked empty-input refusal really retires six Sail instructions
and leaves memory and the caller's buffers unchanged. -/
theorem decode_empty_sail (p : Placement) (authority : Crypto.Baseline.Authority) (s : CPU)
    (entry : s.pc = p.code.base)
    (fetchGrant : ∀ off n, (off, n) ∈ (decodeEmptyPrefix.map fun row => (row.1, row.2.width)) →
      (Access.fetch (s.pc + BitVec.ofNat 64 off) n).permitted s.mem = true)
    (returnGrant : (Access.fetch (s.pc + 0x1b8#64) 2).permitted s.mem = true)
    (offsetGrant : (Access.read (s.reg 10#5 + 8#64) .double).permitted s.mem = true)
    (countGrant : (Access.read (s.reg 10#5 + 16#64) .double).permitted s.mem = true)
    (empty : s.mem.read64 (s.reg 10#5 + 16#64) = 0#64)
    (link : s.reg 1#5 &&& ~~~(1#64) = p.returnAddress)
    {P : Addr → Prop} (placement : PlacementProof p P)
    (owned : ∀ a, a ∈ addressSpan (s.reg 10#5 + 8#64) 8 ∨
      a ∈ addressSpan (s.reg 10#5 + 16#64) 8 → P a)
    (image : LinkedImage p.code.base s) {m : Machine} (board : ScalarBoard m)
    (related : StateAgrees m s) {fuel : Nat} (enough : 6 ≤ fuel) :
    ∃ trace out, target.run p authority (fun _ bytes => bytes) fuel ⟨s, m⟩ = some (out, trace) ∧
      trace.length = 6 ∧ target.status out = 2 ∧ out.cpu.mem = s.mem := by
  obtain ⟨trace, out, path, count, status, unchanged, addressed⟩ :=
    decode_empty_path p s entry fetchGrant returnGrant offsetGrant countGrant empty link
  have memory : ∀ e ∈ trace, ∀ a ∈ e.reads ++ e.writes, P a :=
    fun e member a visited => owned a (addressed e member a visited)
  obtain ⟨machine, actual, matched⟩ := path.runSail (fun _ _ _ _ => rfl) placement image memory
    board related (count.symm ▸ enough)
  refine ⟨trace, ⟨out, machine⟩, actual, count, ?_, unchanged⟩
  change ((readGpr machine 10#5).getD 0).toNat = 2
  rw [matched.regs.gprs, status]
  rfl

#print axioms decode_empty_path
#print axioms decode_empty_sail

end Rlp.RISCV64
