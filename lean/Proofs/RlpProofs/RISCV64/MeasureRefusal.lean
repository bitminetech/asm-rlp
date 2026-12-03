import RlpProofs.RISCV64.IdlePrefix

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Access CPU Instruction)
open Crypto.RISCV64.SailPort
open Rlp.Baseline (Placement Event)
open Rlp.Reference

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem measure_prelude_ready (p : Placement) (s : CPU)
    (entry : s.pc = Routine.measure.address p.code.base)
    (fetchGrant : ∀ off n, (off, n) ∈ (measurePrelude.map fun site => (site.1, site.2.width)) →
      (Access.fetch (s.pc + BitVec.ofNat 64 off) n).permitted s.mem = true)
    (headers : (Access.read (s.reg 10#5 + 8#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 10#5 + 16#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 11#5 + 8#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 12#5) .double).permitted s.mem = true) :
    readySites .measure p s measurePrelude := by
  let permit (off n : Nat) (inside : (off, n) ∈ (measurePrelude.map fun site => (site.1, site.2.width))) :=
    fetchGrant off n inside
  have g0 := permit 0 2 (by decide)
  have g2 := permit 2 2 (by decide)
  have g4 := permit 4 2 (by decide)
  have g6 := permit 6 2 (by decide)
  have g8 := permit 8 2 (by decide)
  have ga := permit 0xa 4 (by decide)
  have ge := permit 0xe 4 (by decide)
  have g12 := permit 0x12 2 (by decide)
  have g14 := permit 0x14 4 (by decide)
  simp only [BitVec.add_zero] at g0
  have aligned : s.pc.toNat % 2 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp g0).1
  obtain ⟨hItemOff, hCount, hDataOff, hScratch⟩ := headers
  simp only [readySites, measurePrelude, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  simp [← entry, BitVec.add_assoc, g0, g2, g4, g6, g8, ga, ge, g12, g14,
    aligned, hItemOff, hCount, hDataOff, hScratch]
  omega


set_option maxRecDepth 32768 in
theorem measure_prelude_link (s : CPU) : (runMeasurePrelude s).reg 1#5 = s.reg 1#5 := by
  simp only [runMeasurePrelude, measurePrelude, List.foldl_cons, List.foldl_nil, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  split <;> simp [CPU.reg, CPU.put, CPU.advance]

/-- The short-scratch path reads just four ABI header words. -/
def MeasureHeaderByte (s : CPU) (a : Addr) : Prop :=
  a ∈ addressSpan (s.reg 10#5 + 8#64) 8 ∨
  a ∈ addressSpan (s.reg 10#5 + 16#64) 8 ∨
  a ∈ addressSpan (s.reg 11#5 + 8#64) 8 ∨
  a ∈ addressSpan (s.reg 12#5) 8

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem refusal_data (s : CPU) :
    let next := runMeasurePrelude s
    let tail := [observation MeasureExit.capacity.setStatus next,
      observation measureRet (MeasureExit.capacity.setStatus.step next)]
    ∀ event ∈ observeSites s measurePrelude ++ tail,
      ∀ a ∈ event.reads ++ event.writes, MeasureHeaderByte s a := by
  simp [observeSites, measurePrelude, Op.step, observation, Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, MeasureExit.setStatus, measureRet,
    Instruction.step, MeasureHeaderByte, Crypto.RISCV64.Width.bytes]
  aesop

theorem measure_capacity_path (p : Placement) (s : CPU)
    {offset dataOffset count extent capacity : Nat}
    (entry : s.pc = Routine.measure.address p.code.base)
    (fetchGrant : ∀ off n, (off, n) ∈ (measurePrelude.map fun site => (site.1, site.2.width)) →
      (Access.fetch (s.pc + BitVec.ofNat 64 off) n).permitted s.mem = true)
    (statusGrant : (Access.fetch (s.pc + 0xc6#64) 2).permitted s.mem = true)
    (returnGrant : (Access.fetch (s.pc + 0xc8#64) 2).permitted s.mem = true)
    (headers : (Access.read (s.reg 10#5 + 8#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 10#5 + 16#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 11#5 + 8#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 12#5) .double).permitted s.mem = true)
    (itemOff : Rlp.Layout.WordAt s.mem.read8 (s.reg 10) 8 offset)
    (itemCount : Rlp.Layout.WordAt s.mem.read8 (s.reg 10) 16 count)
    (dataOff : Rlp.Layout.WordAt s.mem.read8 (s.reg 11) 8 dataOffset)
    (scratch : Rlp.Layout.WordAt s.mem.read8 (s.reg 12) 0 capacity)
    (header : 24 ≤ offset) (fits : offset + 32 * count ≤ extent) (limit : extent < wordLimit)
    (short : capacity < scratchSize count)
    (link : s.reg 1#5 &&& ~~~(1#64) = p.returnAddress) :
    ∃ trace out, ReturnPath p (fun _ bytes => bytes) 0 s trace out ∧
      trace.length = 11 ∧ out.reg 10#5 = 1#64 ∧ out.mem = s.mem ∧
      (∀ event ∈ trace, ∀ a ∈ event.reads ++ event.writes, MeasureHeaderByte s a) := by
  let prelude := runMeasurePrelude s
  have effect := measure_prelude_effect s itemOff itemCount dataOff scratch header fits limit
  dsimp only at effect
  have pc : prelude.pc = s.pc + 0xc6#64 := by simpa [short] using effect.2.2.2.2.2.1
  have mem : prelude.mem = s.mem := effect.2.2.2.2.2.2
  have statusGrant' : (Access.fetch prelude.pc 2).permitted prelude.mem = true := by simpa only [pc, mem] using statusGrant
  have returnGrant' : (Access.fetch (prelude.pc + 2#64) 2).permitted prelude.mem = true := by
    simpa only [pc, mem, BitVec.add_assoc] using returnGrant
  have aligned : prelude.pc.toNat % 2 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp statusGrant').1
  have linked : prelude.reg 1#5 &&& ~~~(1#64) = p.returnAddress := by
    simpa only [prelude, measure_prelude_link] using link
  have atExit : prelude.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 MeasureExit.capacity.offset := by
    rw [pc, entry]
    rfl
  let exit := MeasureExit.capacity.setStatus.step prelude
  let out := measureRet.step exit
  have tail := MeasureExit.capacity.returnPath p measurePrelude.length prelude atExit aligned linked statusGrant' returnGrant'
  have checked : ∀ site ∈ measurePrelude, Routine.measure.opAt site.1 = some site.2 ∧
      decide (site.2.flow 0 = .ret) = false := by
    have branches : measurePrelude.all (fun site => !decide (site.2.flow 0 = .ret)) = true := by decide +kernel
    intro site member
    exact ⟨measure_prelude_sites site member, by simpa using (List.all_eq_true.mp branches site member)⟩
  have whole := prefix_of_sites .measure p s 0 measurePrelude checked (measure_prelude_ready p s entry fetchGrant headers) tail
  exact ⟨_, out, whole, rfl, (MeasureExit.capacity.effect prelude).1,
    (MeasureExit.capacity.effect prelude).2.2.1.trans mem, refusal_data s⟩

/-- The refusal executes on the pinned Sail semantics with an idle caller
    environment. Only the four header words need data placement. -/
theorem measure_capacity_sail (p : Placement) (authority : Crypto.Baseline.Authority) (s : CPU)
    {offset dataOffset count extent capacity : Nat}
    (entry : s.pc = Routine.measure.address p.code.base)
    (fetchGrant : ∀ off n, (off, n) ∈ (measurePrelude.map fun site => (site.1, site.2.width)) →
      (Access.fetch (s.pc + BitVec.ofNat 64 off) n).permitted s.mem = true)
    (statusGrant : (Access.fetch (s.pc + 0xc6#64) 2).permitted s.mem = true)
    (returnGrant : (Access.fetch (s.pc + 0xc8#64) 2).permitted s.mem = true)
    (headers : (Access.read (s.reg 10#5 + 8#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 10#5 + 16#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 11#5 + 8#64) .double).permitted s.mem = true ∧
      (Access.read (s.reg 12#5) .double).permitted s.mem = true)
    (itemOff : Rlp.Layout.WordAt s.mem.read8 (s.reg 10) 8 offset)
    (itemCount : Rlp.Layout.WordAt s.mem.read8 (s.reg 10) 16 count)
    (dataOff : Rlp.Layout.WordAt s.mem.read8 (s.reg 11) 8 dataOffset)
    (scratch : Rlp.Layout.WordAt s.mem.read8 (s.reg 12) 0 capacity)
    (header : 24 ≤ offset) (fits : offset + 32 * count ≤ extent) (limit : extent < wordLimit)
    (short : capacity < scratchSize count)
    (link : s.reg 1#5 &&& ~~~(1#64) = p.returnAddress)
    {P : Addr → Prop} (placement : PlacementProof p P)
    (owned : ∀ a, MeasureHeaderByte s a → P a)
    (image : LinkedImage p.code.base s) {m : Machine} (board : ScalarBoard m)
    (related : StateAgrees m s) {fuel : Nat} (enough : 11 ≤ fuel) :
    ∃ trace out, target.run p authority (fun _ bytes => bytes) fuel ⟨s, m⟩ = some (out, trace) ∧
      trace.length = 11 ∧ target.status out = 1 ∧ out.cpu.mem = s.mem := by
  obtain ⟨trace, out, path, count, status, unchanged, addressed⟩ := measure_capacity_path p s
    entry fetchGrant statusGrant returnGrant headers itemOff itemCount dataOff scratch header fits limit short link
  have writes : ∀ event ∈ trace, ∀ a ∈ event.reads ++ event.writes, P a :=
    fun event member a visited => owned a (addressed event member a visited)
  obtain ⟨machine, actual, matched⟩ := path.runSail (fun _ _ _ _ => rfl) placement image writes board related
    (count.symm ▸ enough)
  refine ⟨trace, ⟨out, machine⟩, actual, count, ?_, unchanged⟩
  change ((readGpr machine 10#5).getD 0).toNat = 1
  rw [matched.regs.gprs, status]
  rfl

#print axioms measure_capacity_path
#print axioms measure_capacity_sail

end Rlp.RISCV64
