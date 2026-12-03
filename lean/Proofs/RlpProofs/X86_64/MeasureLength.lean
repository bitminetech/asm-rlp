import RlpProofs.X86_64.MeasureHeader
import RlpProofs.X86_64.MeasureReturn

namespace Rlp.X86_64

open X86

def HeaderSite.addOffset : HeaderSite → Nat
  | .leaf => 0x2fa
  | .list => 0x340

def HeaderSite.addSource : HeaderSite → GPR
  | .leaf => .r11
  | .list => .rax

private def HeaderSite.sumForm (site : HeaderSite) : Form :=
  .binary .add .q (.reg .rdi) (.reg site.addSource)

private def addLength (site : HeaderSite) (base : Val) (state : Cpu) : Cpu :=
  let left := state.regs.get .rdi
  let right := state.regs.get site.addSource
  { state with
    regs := state.regs.set .rdi (left + right)
    flags := Flags.add .q left right state.flags
    rip := base + BitVec.ofNat 64 (site.addOffset + 3) }

set_option maxRecDepth 10000 in
/-- Both actual finishing additions set RDI to the encoded length modulo
the word width and set CF exactly when the full length does not fit. -/
theorem measure_finish_add (site : HeaderSite) {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + BitVec.ofNat 64 site.addOffset) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (fetch : allowed ⟨.fetch, base + BitVec.ofNat 64 site.addOffset, 3⟩ = true) :
    stepLoaded base allowed state = some
      (site.sumForm, observation site.sumForm 3 state, addLength site base state) ∧
      ((addLength site base state).regs.get .rdi).toNat =
        ((state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat) % (2 ^ 64) ∧
      (addLength site base state).flags.cf =
        decide (2 ^ 64 ≤ (state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat) := by
  have sem : X86.step ⟨site.sumForm.operation, 3⟩ state = addLength site base state := by
    change X86.step ⟨.bin .add .q (.reg .rdi) (.reg site.addSource), 3⟩ state = _
    rw [step_add_reg_reg .q .rdi site.addSource live, pc]
    simp [addLength, Flags.addResult, Cpu.getReg, BitVec.ofNat_add, BitVec.add_assoc]
  have decode : imageDecode site.addOffset = some (site.sumForm, 3) := by
    cases site <;> decide +kernel
  have actual := stepLoaded_of_image image pc decode live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using fetch)
    (by rw [sem]; exact live)
  rw [sem] at actual
  refine ⟨actual, ?_, ?_⟩
  · simp [addLength, BitVec.toNat_add]
  · simp [addLength, Flags.add, Flags.addCF, Value.uval, Size.bits]

def HeaderSite.finishCost : HeaderSite → Nat
  | .leaf => 3
  | .list => 2

private def HeaderSite.carryDelta : HeaderSite → Val
  | .leaf => 0x58
  | .list => 0x12

private def leafStoreJump : Form := .jump 0x44

set_option maxRecDepth 12000 in
/-- The fitting result follows the real non-overflow edge to the scratch
store. RDI holds the full reference sum without modular reduction. -/
theorem measure_finish_fitting (site : HeaderSite) {base : Val} {state : Cpu}
    {allowed : Access → Bool} {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + BitVec.ofNat 64 site.addOffset) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (storePC : canonical (base + 0x345) = true)
    (f0 : allowed ⟨.fetch, base + BitVec.ofNat 64 site.addOffset, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.addOffset + 3), 2⟩ = true)
    (f2 : site = .leaf → allowed ⟨.fetch, base + 0x2ff, 2⟩ = true)
    (fits : (state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat < 2 ^ 64)
    (continues : ∀ next : Cpu, next.rip = base + 0x345 → next.mem = state.mem → next.ms = none →
      (next.regs.get .rdi).toNat = (state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat →
      (∀ r, r ≠ .rdi → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + site.finishCost) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = site.finishCost ∧ traceReads leading = [] ∧
      traceShape leading = [traceMark base site.addOffset 3, traceMark base (site.addOffset + 3) 2] ++
        (if site = .leaf then [traceMark base 0x2ff 2] else []) ∧
      runUntilReturn base allowed sequential (fuel + site.finishCost) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let added := addLength site base state
  let branch := Form.branch .b site.carryDelta
  let passed : Cpu := { added with rip := base + BitVec.ofNat 64 (site.addOffset + 5) }
  obtain ⟨first, value, carry⟩ := measure_finish_add site pc image live f0
  have nonOverflow : Cc.b.eval added.flags = false := by
    change (addLength site base state).flags.cf = false
    rw [carry, decide_eq_false_iff_not]
    omega
  have safe : Cc.b.eval added.flags = true →
      canonical (added.rip + BitVec.ofNat 64 2 + site.carryDelta) = true := by
    rw [nonOverflow]
    intro impossible
    contradiction
  have sem : X86.step ⟨branch.operation, 2⟩ added = passed := by
    change X86.step ⟨.jcc .b site.carryDelta, 2⟩ added = _
    rw [step_jcc .b site.carryDelta (by exact live) safe, nonOverflow]
    cases site <;> simp [passed, added, addLength, HeaderSite.addOffset, BitVec.add_assoc]
  have decoded : imageDecode (site.addOffset + 3) = some (branch, 2) := by
    cases site <;> decide +kernel
  have second := stepLoaded_of_image (state := added) image rfl decoded live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + BitVec.ofNat 64 (site.addOffset + 3), 2⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem]; exact live)
  rw [sem] at second
  have kept (r : GPR) (other : r ≠ .rdi) : passed.regs.get r = state.regs.get r :=
    Regs.get_set_ne _ _ _ _ (Ne.symm other)
  have measured : (passed.regs.get .rdi).toNat =
      (state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat := by
    change ((addLength site base state).regs.get .rdi).toNat = _
    rwa [Nat.mod_eq_of_lt fits] at value
  cases site with
  | list =>
    obtain ⟨out, tail, run, result⟩ := continues passed rfl rfl live measured kept
    refine ⟨out, [observation HeaderSite.list.sumForm 3 state, observation branch 2 added],
      tail, rfl, rfl, ?_, ?_, result⟩
    · simp [traceShape, Event.normalized, traceMark, observation, pc, branch, added, addLength, HeaderSite.sumForm, HeaderSite.addSource, HeaderSite.addOffset, passed, leafStoreJump] <;> rfl
    · exact runUntilReturn_prepend first (.inl (by decide))
        (runUntilReturn_prepend second (.inl (by decide)) run)
  | leaf =>
    let final : Cpu := { passed with rip := base + 0x345 }
    have jumpTarget : passed.rip + BitVec.ofNat 64 2 + 0x44 = base + 0x345 := by
      simp [passed, HeaderSite.addOffset, BitVec.add_assoc]
    have jumpSafe : canonical (passed.rip + BitVec.ofNat 64 2 + 0x44) = true := by rwa [jumpTarget]
    have jump : X86.step ⟨leafStoreJump.operation, 2⟩ passed = final := by
      change X86.step ⟨.jmp (.rel 0x44), 2⟩ passed = _
      rw [step_jmp_rel 0x44 (by exact live) jumpSafe, jumpTarget]
    have third := stepLoaded_of_image (state := passed) image rfl
      (show imageDecode 0x2ff = some (leafStoreJump, 2) by decide +kernel) live (allowed := allowed)
      (by
        change (allowed ⟨.fetch, base + 0x2ff, 2⟩ && true) = true
        exact congrArg (fun b => b && true) (f2 rfl))
      (by rw [jump]; exact live)
    rw [jump] at third
    obtain ⟨out, tail, run, result⟩ := continues final rfl rfl live measured kept
    refine ⟨out, [observation HeaderSite.leaf.sumForm 3 state, observation branch 2 added,
      observation leafStoreJump 2 passed], tail, rfl, rfl, ?_, ?_, result⟩
    · simp [traceShape, Event.normalized, traceMark, observation, pc, branch, added, addLength, HeaderSite.sumForm, HeaderSite.addSource, HeaderSite.addOffset, passed, leafStoreJump] <;> rfl
    · exact runUntilReturn_prepend first (.inl (by decide))
        (runUntilReturn_prepend second (.inl (by decide))
          (runUntilReturn_prepend third (.inl (by decide)) run))

set_option maxRecDepth 12000 in
/-- A carry from either encoded-length addition exits through the common
length-overflow return without storing a truncated length. -/
theorem measure_finish_overflow (site : HeaderSite) {base : Val} {state : Cpu}
    {allowed : Access → Bool} (tick : Nat)
    (pc : state.rip = base + BitVec.ofNat 64 site.addOffset) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (branchTarget : canonical (base + 0x357) = true)
    (returnTarget : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (f0 : allowed ⟨.fetch, base + BitVec.ofNat 64 site.addOffset, 3⟩ = true)
    (f1 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.addOffset + 3), 2⟩ = true)
    (statusGrant : allowed ⟨.fetch, base + 0x357, 5⟩ = true)
    (returnGrant : allowed ⟨.fetch, base + 0x35c, 1⟩ = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true)
    (overflow : 2 ^ 64 ≤ (state.regs.get .rdi).toNat + (state.regs.get site.addSource).toNat) :
    ∃ out trace, runUntilReturn base allowed sequential 4 0 tick state = some (out, trace) ∧
      out.regs.get .rax = 7 ∧ out.rip = state.mem.readSize .q (state.regs.get .rsp) ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.mem = state.mem ∧
      out.ms = none ∧ trace.length = 4 ∧
      traceReads trace = (Access.mk .read (state.regs.get .rsp) 8).addresses ∧
      traceShape trace = [traceMark base site.addOffset 3, traceMark base (site.addOffset + 3) 2] ++
        measureExitShape base (state.regs.get .rsp) 0x357 5 := by
  let added := addLength site base state
  let branch := Form.branch .b site.carryDelta
  let destination := { added with rip := base + 0x357 }
  obtain ⟨first, _, carry⟩ := measure_finish_add site pc image live f0
  have taken : Cc.b.eval added.flags = true := by
    change (addLength site base state).flags.cf = true
    rw [carry, decide_eq_true_eq]
    exact overflow
  have jumpTarget : added.rip + BitVec.ofNat 64 2 + site.carryDelta = base + 0x357 := by
    cases site <;> simp [added, addLength, HeaderSite.addOffset, HeaderSite.carryDelta, BitVec.add_assoc]
  have safe : Cc.b.eval added.flags = true →
      canonical (added.rip + BitVec.ofNat 64 2 + site.carryDelta) = true := by
    rw [jumpTarget]
    exact fun _ => branchTarget
  have sem : X86.step ⟨branch.operation, 2⟩ added = destination := by
    change X86.step ⟨.jcc .b site.carryDelta, 2⟩ added = _
    rw [step_jcc .b site.carryDelta (by exact live) safe, taken, jumpTarget]
    rfl
  have decoded : imageDecode (site.addOffset + 3) = some (branch, 2) := by
    cases site <;> decide +kernel
  have second := stepLoaded_of_image (state := added) image rfl decoded live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + BitVec.ofNat 64 (site.addOffset + 3), 2⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem]; exact live)
  rw [sem] at second
  have rsp : destination.regs.get .rsp = state.regs.get .rsp :=
    Regs.get_set_ne state.regs .rdi .rsp _ (by decide)
  have link : canonical (destination.mem.readSize .q (destination.regs.get .rsp)) = true := by
    rw [rsp]
    exact returnTarget
  have grants : allowed ⟨.read, destination.regs.get .rsp, 8⟩ = true := by
    rwa [rsp]
  obtain ⟨out, tail, actual, length, rip, rax, sp, mem, running, observedReads, returnShape⟩ :=
    MeasureExit.returns .overflow (state := destination) (tick + 2)
      rfl image live link statusGrant returnGrant grants
  refine ⟨out, observation site.sumForm 3 state :: observation branch 2 added :: tail,
    runUntilReturn_prepend first (.inl (by cases site <;> decide))
        (runUntilReturn_prepend second (.inl (by cases site <;> decide)) actual),
    rax, ?_, ?_, mem, running, by simp [length], ?_, ?_⟩
  · simpa only [rsp] using rip
  · simpa only [rsp] using sp
  · change traceReads tail = _
    simpa only [rsp] using observedReads
  · rw [show observation site.sumForm 3 state :: observation branch 2 added :: tail =
        [observation site.sumForm 3 state, observation branch 2 added] ++ tail by rfl, traceShape_append, returnShape, rsp]
    cases site <;>
      simp [traceShape, Event.normalized, traceMark, observation, pc, branch, added, addLength, HeaderSite.sumForm, HeaderSite.addSource, HeaderSite.addOffset,
        MeasureExit.offset, MeasureExit.width] <;> rfl

end Rlp.X86_64
