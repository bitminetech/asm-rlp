import RlpProofs.RISCV64.MeasurePrelude
import RlpProofs.RISCV64.RunProof

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access CPU Instruction)
open Rlp.Reference
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

inductive MeasureExit where
  | success | capacity | lengthOverflow

def MeasureExit.offset : MeasureExit → Nat
  | .success => 0xc2
  | .capacity => 0xc6
  | .lengthOverflow => 0xca

def MeasureExit.status : MeasureExit → Nat
  | .success => 0
  | .capacity => Status.bufferTooSmall.code
  | .lengthOverflow => Status.lengthOverflow.code

def MeasureExit.setStatus (e : MeasureExit) : Op :=
  scalar ⟨.addi 10 0 (BitVec.ofNat 64 e.status), 2⟩

def measureRet : Op := scalar ⟨.ret, 2⟩

theorem MeasureExit.sites (e : MeasureExit) :
    Routine.measure.opAt e.offset = some e.setStatus ∧
    Routine.measure.opAt (e.offset + 2) = some measureRet := by
  cases e <;> decide +kernel

/-- The two linked instructions at each measure exit set only the status
    register and return through the link. -/
theorem MeasureExit.effect (e : MeasureExit) (s : CPU) :
    let out := measureRet.step (e.setStatus.step s)
    out.reg 10 = BitVec.ofNat 64 e.status ∧
      out.pc = s.reg 1 &&& ~~~(1#64) ∧ out.mem = s.mem ∧
      ∀ r, r ≠ 10 → out.reg r = s.reg r := by
  simp only [measureRet, MeasureExit.setStatus, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  let t := (s.advance 2).put 10#5 (s.reg 0#5 + BitVec.ofNat 64 e.status)
  change t.reg 10#5 = _ ∧ _ = _ ∧ _ = _ ∧ (∀ r, r ≠ 10 → t.reg r = s.reg r)
  constructor
  · change t.reg 10#5 = _
    dsimp only [t]
    rw [Crypto.RISCV64.reg_put]
    simp [CPU.reg]
  · refine ⟨?_, rfl, ?_⟩
    · change t.reg 1#5 &&& ~~~(1#64) = s.reg 1#5 &&& ~~~(1#64)
      simp [t]
    ·
      intro r different
      have ne : r ≠ 10#5 := different
      by_cases zero : r = 0#5
      · simp [zero, CPU.reg]
      · simp [t, zero, ne]

theorem resumeIdle (tick : Nat) (s : CPU) :
    resumedCPU (fun _ bytes => bytes) tick s = s := by
  unfold resumedCPU
  rw [overlay_idle]
  cases s
  rfl

theorem MeasureExit.returnPath (e : MeasureExit) (p : Rlp.Baseline.Placement) (tick : Nat) (s : CPU)
    (entry : s.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 e.offset)
    (aligned : s.pc.toNat % 2 = 0)
    (link : s.reg 1#5 &&& ~~~(1#64) = p.returnAddress)
    (statusGrant : (Access.fetch s.pc 2).permitted s.mem = true)
    (returnGrant : (Access.fetch (s.pc + 2#64) 2).permitted s.mem = true) :
    let next := e.setStatus.step s
    let out := measureRet.step next
    ReturnPath p (fun _ bytes => bytes) tick s [observation e.setStatus s, observation measureRet next] out := by
  dsimp only
  have statusReady : Ready p.code.base s e.setStatus :=
    ⟨⟨.measure, e.offset, entry, e.sites.1⟩, aligned, by
      change ([Access.fetch s.pc 2].all (Access.permitted s.mem)) = true
      simp [statusGrant]⟩
  have continues : atCallerReturn p e.setStatus (e.setStatus.step s) = false := by
    cases e <;> rfl
  let next := e.setStatus.step s
  have nextPC : next.pc = s.pc + 2#64 := rfl
  have nextMem : next.mem = s.mem := rfl
  have nextSite : next.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (e.offset + 2) := by
    rw [nextPC, entry, BitVec.add_assoc, BitVec.ofNat_add]
  have nextAligned : next.pc.toNat % 2 = 0 := by
    rw [nextPC, BitVec.toNat_add]
    change (s.pc.toNat + 2) % 2^64 % 2 = 0
    omega
  have retReady : Ready p.code.base next measureRet :=
    ⟨⟨.measure, e.offset + 2, nextSite, e.sites.2⟩,
      nextAligned, by
        change ([Access.fetch next.pc 2].all (Access.permitted next.mem)) = true
        simp [nextPC, nextMem, returnGrant]⟩
  have returned : atCallerReturn p measureRet (measureRet.step next) = true := by
    have pc := (e.effect s).2.1.trans link
    change (true && ((measureRet.step next).pc == p.returnAddress)) = true
    change (measureRet.step next).pc = p.returnAddress at pc
    simp [pc]
  have tail := ReturnPath.last (p := p) (advance := fun _ bytes => bytes) (tick := tick + 1)
    (s := next) (op := measureRet) (by simpa only [resumeIdle] using retReady)
    (by simpa only [resumeIdle] using returned)
  have path := ReturnPath.next (p := p) (advance := fun _ bytes => bytes) (tick := tick)
    (s := s) (op := e.setStatus) (by simpa only [resumeIdle] using statusReady)
    (by simpa only [resumeIdle] using continues) (by simpa only [resumeIdle] using tail)
  simpa only [resumeIdle] using path

#print axioms MeasureExit.sites
#print axioms MeasureExit.effect
#print axioms MeasureExit.returnPath

end Rlp.RISCV64
