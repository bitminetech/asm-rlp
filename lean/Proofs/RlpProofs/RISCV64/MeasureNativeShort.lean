import RlpProofs.RISCV64.CompleteSail
import RlpProofs.RISCV64.MeasureOperands
import RlpProofs.RISCV64.MeasureNative
import RlpProofs.RISCV64.MeasureHeaderScope
import RlpProofs.RISCV64.ControlEffects
import RlpProofs.RISCV64.MeasureStack
import RlpProofs.RISCV64.MeasurePreludeEligible
import RlpProofs.RISCV64.MeasureEligibleFree

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Memory Preserves Region)
open Rlp.Reference Rlp.Layout
open Crypto.ARM64.Imported (read8_of_cell)

private theorem maskEven (addr : Addr) (aligned : addr.toNat % 2 = 0) :
    addr &&& ~~~(1#64) = addr := by
  have bit : addr &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have all : (1#64 ||| ~~~(1#64)) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1#64) = (addr &&& 1#64) ||| (addr &&& ~~~(1#64)) := by rw [bit, BitVec.zero_or]
    _ = addr &&& (1#64 ||| ~~~(1#64)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [all, BitVec.and_allOnes]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- The insufficient-scratch check executes on Sail for every admitted ABI
    measure call with too little scratch, under arbitrary writes outside its
    borrowed regions. The eleven instructions make no stores. -/
theorem measure_native_short {p : Rlp.Baseline.Placement} {auth : Authority} {state : State}
    {items dataRegion scratch : Region} {itemsOff dataOff : Nat} {rs : Array Record} {data : ByteArray}
    (valid : (Call.measure items dataRegion scratch itemsOff dataOff rs data).valid state.cpu.mem.read8)
    (place : p.valid (Call.measure items dataRegion scratch itemsOff dataOff rs data) auth)
    (machine : Entry (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth state)
    (capacity : scratch.bytes < scratchSize rs.size)
    {advance : Nat → Memory → Memory}
    (preserves : Preserves (p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data)) advance) :
    ∃ out trace, target.run p auth advance (2048 * (1 + rs.size)) state = some (out, trace) ∧
      trace.length = 11 ∧ target.returned p state out ∧ MeasurementResult scratch rs data out ∧
      (∀ addr, p.footprint (Call.measure items dataRegion scratch itemsOff dataOff rs data) addr →
        out.cpu.mem.read8 addr = state.cpu.mem.read8 addr) ∧
      (advance = (fun _ bytes => bytes) → out.cpu.mem = state.cpu.mem) ∧
      target.callsAndEffects .measure state trace ∧ target.timing state trace ∧
      (∀ addr, (Region.mk scratch.base 8).Contains addr → out.cpu.mem.read8 addr = state.cpu.mem.read8 addr) ∧
      (p.stack.bytes = 0 → Rlp.Baseline.SafeTrace
        (Call.measure items dataRegion scratch itemsOff dataOff rs data) p auth [] trace) := by
  let c := Call.measure items dataRegion scratch itemsOff dataOff rs data
  have args : ItemsAt state.cpu.mem.read8 items itemsOff rs ∧ ByteListAt state.cpu.mem.read8 dataRegion dataOff data ∧
      WellFormed rs data ∧ Sized state.cpu.mem.read8 scratch := valid
  obtain ⟨itemsAt, dataAt, wf, scratchAt⟩ := args
  have arg0 : state.cpu.reg 10#5 = items.base := machine.registers ⟨0, by change 0 < 3; decide⟩
  have arg1 : state.cpu.reg 11#5 = dataRegion.base := machine.registers ⟨1, by change 1 < 3; decide⟩
  have arg2 : state.cpu.reg 12#5 = scratch.base := machine.registers ⟨2, by change 2 < 3; decide⟩
  have pc : state.cpu.pc = Routine.measure.address p.code.base := machine.pc
  let prelude := runMeasurePrelude state.cpu
  let exit := MeasureExit.capacity
  let beforeRet := exit.setStatus.step prelude
  let out := measureRet.step beforeRet
  have fields := measure_prelude_effect state.cpu
    (by simpa [arg0] using itemsAt.1.2.2.2.2.1) (by simpa [arg0] using itemsAt.1.2.2.2.2.2)
    (by simpa [arg1] using dataAt.1.2.2.2.2.1) (by simpa [arg2] using scratchAt.2.2.2)
    itemsAt.1.2.1 itemsAt.1.2.2.2.1 itemsAt.1.1.2.2.2.1
  have atStatus : prelude.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 exit.offset := by
    have branch : prelude.pc = _ := fields.2.2.2.2.2.1
    rw [branch, if_pos capacity, pc]
    rfl
  have atRet : beforeRet.pc = Routine.measure.address p.code.base + BitVec.ofNat 64 (exit.offset + 2) := by
    change prelude.pc + 2#64 = _
    rw [atStatus, BitVec.ofNat_add, BitVec.add_assoc]
  have p0 := measure_prelude_control state.cpu pc
  have p1 : ControlPath .measure p.code.base prelude [(prelude, exit.setStatus)] beforeRet :=
    .cons atStatus exit.sites.1 (.nil _)
  let rows := positionRows state.cpu measurePrelude ++ [(prelude, exit.setStatus)]
  have path : ControlPath .measure p.code.base state.cpu rows beforeRet := p0.append p1
  have beforeLink : prelude.reg 1#5 = state.cpu.reg 1#5 := by
    apply measure_frame_rows
    have stable : measurePrelude.all (fun row => decide (1#5 ∉ measureWrites row.2)) = true := by decide +kernel
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp stable row member)
  have effect := exit.effect prelude
  have returns : out.pc = p.returnAddress := by
    have published : out.pc = prelude.reg 1#5 &&& ~~~(1#64) := effect.2.1
    rw [published, beforeLink, machine.link]
    exact maskEven _ machine.linkAligned
  have noWrites : out.mem = state.cpu.mem := effect.2.2.1.trans fields.2.2.2.2.2.2
  have headScope : AuthorizedRows c p (positionRows state.cpu measurePrelude) :=
    measure_prelude_operands state.cpu arg0 arg1 arg2 itemsAt dataAt scratchAt
  have autor : AuthorizedRows c p rows :=
    headScope.append (free_rows [(0, exit.setStatus)] prelude (by decide))
  have perms := machine.data_grants place path autor
  have fuel : rows.length + 1 ≤ 2048 * (1 + rs.size) := by
    change 11 ≤ 2048 * (1 + rs.size)
    omega
  obtain ⟨final, ran, related, matched⟩ :=
    path.runArchSail machine exit.sites.2 atRet place.2.2.2.1 rfl returns perms preserves fuel
  have regsEq : out.regs = final.cpu.regs := related.registers
  have complete : ControlPath .measure p.code.base state.cpu (rows ++ [(beforeRet, measureRet)]) out :=
    path.append (.cons atRet exit.sites.2 (.nil _))
  have covered : AuthorizedRows c p (rows ++ [(beforeRet, measureRet)]) := by
    apply autor.append
    intro row seen access accessed
    obtain rfl := List.mem_singleton.mp seen
    change access ∈ [Access.fetch beforeRet.pc 2] at accessed
    obtain rfl := List.mem_singleton.mp accessed
    exact True.intro
  have actualGrants := machine.data_grants place complete covered
  have permitted := complete.all_grants machine (fun row seen a member isData => (actualGrants row seen a member isData).1)
  refine ⟨final, _, ran, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [matched.regs.pc, ← related.pc, returns]
    · intro reg saved
      rw [matched.regs.gprs, machine.view.regs.gprs]
      have regCopy : final.cpu.reg reg = out.reg reg := by simp only [CPU.reg, regsEq]
      have atCaller : out.reg reg = beforeRet.reg reg := measure_frame_op _ _ _ (by
        change reg ∉ ([] : List Crypto.RISCV64.Reg)
        simp)
      rw [regCopy, atCaller, path.measure_saved saved]
  · unfold MeasurementResult
    rw [measure_short rs data _ capacity]
    change ((readGpr final.machine 10#5).getD 0).toNat = 1
    rw [matched.regs.gprs]
    have regCopy : final.cpu.reg 10#5 = out.reg 10#5 := by simp only [CPU.reg, regsEq]
    have statusWord : out.reg 10#5 = 1#64 := effect.1
    rw [regCopy, statusWord]
    rfl
  · intro addr held
    exact (read8_of_cell addr (related.memory addr held).symm).trans (congrArg (·.read8 addr) noWrites)
  · intro idle
    obtain ⟨m, actual, _⟩ := path.runIdleSail machine exit.sites.2 atRet place.2.2.2.1 rfl returns perms fuel
    rw [idle, actual] at ran
    have same := congrArg (fun value : State × List Rlp.Baseline.Event => value.1.cpu.mem) (Option.some.inj ran)
    exact same.symm.trans noWrites

  · simpa only [List.map_append, List.map_cons, List.map_nil] using complete.measure_effects pc
  · simpa only [List.map_append, List.map_cons, List.map_nil] using
      complete.timing machine.image machine.board.decode permitted
  · intro addr header
    have bounds : scratch.base.toNat ≤ addr.toNat ∧ addr.toNat < scratch.base.toNat + 8 := header
    have inside : scratch.Contains addr := by
      have := scratchAt.2.2.1
      unfold Region.Contains
      omega
    have held : p.footprint c addr := ⟨scratch, by simp [c, Call.inputs, Call.mutableRegions], inside⟩
    exact (read8_of_cell addr (related.memory addr held).symm).trans (congrArg (·.read8 addr) noWrites)

  · intro noStack
    have eligibility : EligibleRows c p (fun _ => False) (rows ++ [(beforeRet, measureRet)]) := by
      have first : EligibleRows c p (fun _ => False) (positionRows state.cpu measurePrelude) :=
        measure_prelude_eligible state.cpu arg0 arg1 arg2 itemsAt dataAt scratchAt
      have last : EligibleRows c p (fun _ => False) [(beforeRet, measureRet)] := by
        exact eligible_free_rows [(0, measureRet)] beforeRet (by decide)
      exact (first.append (eligible_free_rows [(0, exit.setStatus)] prelude (by decide))).append last
    have history := eligibility.read_history (written := []) (fun _ h => h.elim)
    have code := complete.code_permissions machine.image machine.baseAligned (machine.code .measure)
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      complete.safe_observations place covered (fun row found => (code row found).2.2)
        (complete.measure_stack machine noStack) history

#print axioms measure_native_short

end Rlp.RISCV64
