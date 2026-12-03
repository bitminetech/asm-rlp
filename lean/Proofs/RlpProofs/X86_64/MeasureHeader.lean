import RlpProofs.X86_64.MeasureLoop
import RlpProofs.ListHeader
import RlpProofs.X86_64.TraceMemory

namespace Rlp.X86_64

open X86 Rlp.Reference

private theorem topBit (x n : Nat) (fits : x < 2 ^ (n + 1)) :
    x.testBit n = true ↔ 2 ^ n ≤ x := by
  have divisor : 0 < (2 : Nat)^n := Nat.two_pow_pos n
  have quotient : x / 2 ^ n < 2 := by
    apply (Nat.div_lt_iff_lt_mul divisor).mpr
    simpa [Nat.pow_succ, Nat.mul_comm] using fits
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.mod_eq_of_lt quotient]
  constructor
  · intro one
    have lower : 1 ≤ x / 2 ^ n := by omega
    have mulBound := (Nat.le_div_iff_mul_le divisor).mp lower
    simpa using mulBound
  · intro lower
    have mulBound : 1 ≤ x / 2 ^ n := (Nat.le_div_iff_mul_le divisor).mpr (by simpa using lower)
    omega

private theorem zeroCount (v : Val) (width : Nat) (nonzero : v.toNat ≠ 0)
    (fits : v.toNat < 2 ^ width) :
    Value.clzN v width = width - 1 - v.toNat.log2 := by
  induction width with
  | zero =>
    simp at fits
    omega
  | succ n ih =>
    have bit : v.getLsbD n = v.toNat.testBit n := rfl
    rw [Value.clzN, bit]
    by_cases high : 2 ^ n ≤ v.toNat
    · rw [if_pos ((topBit _ _ fits).mpr high)]
      have index : v.toNat.log2 = n := (Nat.log2_eq_iff nonzero).mpr ⟨high, fits⟩
      omega
    · have low : v.toNat < 2 ^ n := by omega
      have clear : v.toNat.testBit n = false := by
        cases h : v.toNat.testBit n
        · rfl
        · have set := (topBit v.toNat n fits).mp h
          omega
      rw [if_neg (by simp [clear]), ih low]
      have index : v.toNat.log2 < n := (Nat.log2_lt nonzero).mpr low
      omega

/-- On the nonzero u64 lengths in the long form, the specified BSR index
equals the highest set bit of the reference natural length. -/
theorem bitScanReverse_word (v : Val) (nonzero : v.toNat ≠ 0) :
    Value.bitScanReverse .q v = v.toNat.log2 := by
  have fits : v.toNat < 2 ^ 64 := v.isLt
  have index : v.toNat.log2 < 64 := (Nat.log2_lt nonzero).mpr fits
  simp only [Value.bitScanReverse, Value.clz, Value.trunc_q, Size.bits]
  rw [zeroCount v 64 nonzero fits]
  omega

/-- The three native arithmetic operations after the long-header branch
compute the exact RLP prefix size without word overflow. -/
theorem measure_long_header_arithmetic (v : Val) (long : 56 ≤ v.toNat) :
    (((BitVec.ofNat 64 (Value.bitScanReverse .q v)) >>> 3) + 2).toNat = prefixSize v.toNat := by
  have nonzero : v.toNat ≠ 0 := by omega
  have index : v.toNat.log2 < 64 := (Nat.log2_lt nonzero).mpr v.isLt
  rw [prefix_long long, EthLib.Base.ByteOrder.byteLength_of_ne_zero nonzero, bitScanReverse_word v nonzero]
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have small : v.toNat.log2 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt small]
  change (v.toNat.log2 / 8 + 2) % (2 ^ 64) = 1 + (v.toNat.log2 / 8 + 1)
  have resultFits : v.toNat.log2 / 8 + 2 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt resultFits]
  omega

inductive HeaderSite where
  | leaf
  | list
  deriving DecidableEq

def HeaderSite.scan : HeaderSite → Nat
  | .leaf => 0x2eb
  | .list => 0x334

def HeaderSite.lengthRegister : HeaderSite → GPR
  | .leaf => .r11
  | .list => .rdi

private def HeaderSite.scanForm (site : HeaderSite) : Form :=
  .scan .q .rax (.reg site.lengthRegister)

private def headerShift : Form := .shift .shr .q (.reg .rax) (.imm8 3)
private def headerAdd : Form := .binary .add .q (.reg .rax) (.imm 2)

set_option maxRecDepth 12000 in
private theorem header_image (site : HeaderSite) :
    imageDecode site.scan = some (site.scanForm, 4) ∧
      imageDecode (site.scan + 4) = some (headerShift, 4) ∧
      imageDecode (site.scan + 8) = some (headerAdd, 4) := by
  cases site <;> decide +kernel

set_option maxRecDepth 12000 in
/-- Both instantiated long-header blocks retire BSR, SHR and ADD from the
loaded image and compute the reference header width in RAX. -/
theorem measure_long_header_loaded (site : HeaderSite) {base : Val} {state : Cpu}
    {allowed : Access → Bool} {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + BitVec.ofNat 64 site.scan) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (long : 56 ≤ (state.regs.get site.lengthRegister).toNat)
    (f0 : allowed ⟨.fetch, base + BitVec.ofNat 64 site.scan, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.scan + 4), 4⟩ = true)
    (f2 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.scan + 8), 4⟩ = true)
    (continues : ∀ next : Cpu, next.rip = base + BitVec.ofNat 64 (site.scan + 12) →
      next.mem = state.mem → next.ms = none →
      (∀ r, r ≠ .rax → next.regs.get r = state.regs.get r) →
      (next.regs.get .rax).toNat = prefixSize (state.regs.get site.lengthRegister).toNat →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 3) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 3 ∧ traceReads leading = [] ∧
      traceShape leading = longHeaderShape base site.scan (state.regs.get site.lengthRegister).toNat ∧
      runUntilReturn base allowed sequential (fuel + 3) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let length := state.regs.get site.lengthRegister
  let index := BitVec.ofNat 64 (Value.bitScanReverse .q length)
  let scanned := X86.step ⟨site.scanForm.operation, 4⟩ state
  have scan : scanned = bitScanStep true .q .rax length (state.rip + BitVec.ofNat 64 4) state := by
    simp [scanned, HeaderSite.scanForm, Form.operation, X86.step, live, Cpu.stopped,
      Cpu.readOperand, Cpu.getReg, bitcntEncodable, length, show (Size.q != Size.b) = true by decide]
  have nz : length ≠ 0 := by
    intro zero
    have positive : 56 ≤ length.toNat := long
    simp [zero] at positive
  have nzero : Value.isZero .q length = false := by
    simp only [Value.isZero, Value.trunc_q]
    exact beq_eq_false_iff_ne.mpr nz
  have rip1 : scanned.rip = base + BitVec.ofNat 64 (site.scan + 4) := by
    rw [scan, bitScanStep_rip, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have mem1 : scanned.mem = state.mem := by rw [scan, bitScanStep_mem]
  have live1 : scanned.ms = none := by
    rw [scan]
    simpa [bitScanStep, nzero, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg] using live
  have rax1 : scanned.regs.get .rax = index := by
    rw [scan]
    simp [bitScanStep, nzero, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, index]
  have enable0 : (observation site.scanForm 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ && true) = true
    simpa only [pc, Bool.and_true] using f0
  have first := stepLoaded_of_image image pc (header_image site).1 live enable0 live1
  let shifted := X86.step ⟨headerShift.operation, 4⟩ scanned
  have shiftSem : shifted =
      (let value := index >>> 3
       { scanned with
         regs := scanned.regs.set .rax value
         flags := Flags.shiftFlags .shr .q index value 3
           (scanned.oracle.bits scanned.oracle.cursor)
           (scanned.oracle.bits (scanned.oracle.cursor + 1))
           (scanned.oracle.bits (scanned.oracle.cursor + 2)) scanned.flags
         oracle := { scanned.oracle with cursor := scanned.oracle.cursor + 3 }
         rip := scanned.rip + 4 }) := by
    change X86.step ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩ scanned = _
    rw [step_shift_reg_nonzero .shr .q .rax 3 live1 (by decide)]
    simp [Cpu.getReg, rax1, Flags.shiftCount]
  have rip2 : shifted.rip = base + BitVec.ofNat 64 (site.scan + 8) := by
    rw [shiftSem]
    change scanned.rip + 4 = _
    rw [rip1, BitVec.ofNat_add, BitVec.add_assoc]
    cases site <;> rfl
  have mem2 : shifted.mem = state.mem := by rw [shiftSem]; exact mem1
  have live2 : shifted.ms = none := by rw [shiftSem]; exact live1
  have rax2 : shifted.regs.get .rax = index >>> 3 := by
    rw [shiftSem]
    simp
  have enable1 : (observation headerShift 4 scanned).accesses.all allowed = true := by
    change (allowed ⟨.fetch, scanned.rip, 4⟩ && true) = true
    simpa only [rip1, Bool.and_true] using f1
  have second := stepLoaded_of_image (mem1 ▸ image) rip1 (header_image site).2.1 live1 enable1 live2
  let next := X86.step ⟨headerAdd.operation, 4⟩ shifted
  have addSem : next = { shifted with
      regs := shifted.regs.set .rax ((index >>> 3) + 2)
      flags := Flags.add .q (index >>> 3) 2 shifted.flags
      rip := shifted.rip + 4 } := by
    simp [next, headerAdd, Form.operation, X86.step, Cpu.stopped, live2, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.addResult,
      wellFormed2, Operand.isMem, rax2]
  have rip3 : next.rip = base + BitVec.ofNat 64 (site.scan + 12) := by
    rw [addSem]
    change shifted.rip + 4 = _
    rw [rip2, BitVec.ofNat_add, BitVec.add_assoc]
    cases site <;> rfl
  have mem3 : next.mem = state.mem := by rw [addSem]; exact mem2
  have live3 : next.ms = none := by rw [addSem]; exact live2
  have rax3 : (next.regs.get .rax).toNat = prefixSize length.toNat := by
    rw [addSem]
    simp only [Regs.get_set_same]
    exact measure_long_header_arithmetic length long
  have enable2 : (observation headerAdd 4 shifted).accesses.all allowed = true := by
    change (allowed ⟨.fetch, shifted.rip, 4⟩ && true) = true
    simpa only [rip2, Bool.and_true] using f2
  have third := stepLoaded_of_image (mem2 ▸ image) rip2 (header_image site).2.2 live2 enable2 live3
  have unchanged (r : GPR) (other : r ≠ .rax) : next.regs.get r = state.regs.get r := by
    rw [addSem, shiftSem, scan]
    simp [bitScanStep, nzero, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get_set_ne, Ne.symm other]
  obtain ⟨out, tail, following, result⟩ := continues next rip3 mem3 live3 unchanged rax3
  refine ⟨out, [observation site.scanForm 4 state, observation headerShift 4 scanned,
    observation headerAdd 4 shifted], tail, rfl, (by cases site <;> rfl), ?_, ?_, result⟩
  · cases site <;>
      simp [traceShape, Event.normalized, longHeaderShape, traceMark, observation, pc, rip1, rip2,
        HeaderSite.scanForm, HeaderSite.lengthRegister, headerShift, headerAdd, Cpu.readOperand, Cpu.getReg,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  · exact runUntilReturn_prepend first (.inl (by cases site <;> decide))
      (runUntilReturn_prepend second (.inl (by decide))
        (runUntilReturn_prepend third (.inl (by decide)) following))

def HeaderSite.start : HeaderSite → Nat
  | .leaf => 0x2de
  | .list => 0x327

private def headerOne : Form := .move .q (.reg .rax) (.imm 1)

private def HeaderSite.threshold (site : HeaderSite) : Form :=
  .binary .cmp .q (.reg site.lengthRegister) (.imm 56)

private def shortHeaderBranch : Form := .branch .b 12

set_option maxRecDepth 12000 in
private theorem threshold_image (site : HeaderSite) :
    imageDecode site.start = some (headerOne, 7) ∧
      imageDecode (site.start + 7) = some (site.threshold, 4) ∧
      imageDecode (site.start + 11) = some (shortHeaderBranch, 2) := by
  cases site <;> decide +kernel

set_option maxRecDepth 12000 in
/-- The fetched threshold path selects the short or long header. In both
cases RAX contains the reference prefix length at the same successor PC. -/
theorem measure_header_loaded (site : HeaderSite) {base : Val} {state : Cpu}
    {allowed : Access → Bool} {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + BitVec.ofNat 64 site.start) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (canonicalEnd : canonical (base + BitVec.ofNat 64 (site.scan + 12)) = true)
    (f0 : allowed ⟨.fetch, base + BitVec.ofNat 64 site.start, 7⟩ = true)
    (f1 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.start + 7), 4⟩ = true)
    (f2 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.start + 11), 2⟩ = true)
    (f3 : allowed ⟨.fetch, base + BitVec.ofNat 64 site.scan, 4⟩ = true)
    (f4 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.scan + 4), 4⟩ = true)
    (f5 : allowed ⟨.fetch, base + BitVec.ofNat 64 (site.scan + 8), 4⟩ = true)
    (continues : ∀ extra ∈ [3, 6], ∀ next : Cpu,
      next.rip = base + BitVec.ofNat 64 (site.scan + 12) → next.mem = state.mem → next.ms = none →
      (∀ r, r ≠ .rax → next.regs.get r = state.regs.get r) →
      (next.regs.get .rax).toNat = prefixSize (state.regs.get site.lengthRegister).toNat →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + extra) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length ∈ [3, 6] ∧ traceReads leading = [] ∧
      traceShape leading = measureHeaderShape base site.start (state.regs.get site.lengthRegister).toNat ∧
      runUntilReturn base allowed sequential (fuel + leading.length) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let data := state.regs.get site.lengthRegister
  let initialized : Cpu := { state with
    regs := state.regs.set .rax 1
    rip := base + BitVec.ofNat 64 (site.start + 7) }
  let compared : Cpu := { initialized with
    flags := Flags.sub .q data 56 state.flags
    rip := base + BitVec.ofNat 64 (site.start + 11) }
  have notDest : site.lengthRegister ≠ .rax := by cases site <;> decide
  have sem0 : X86.step ⟨headerOne.operation, 7⟩ state = initialized := by
    change X86.step ⟨.mov .q (.reg .rax) (.imm 1), 7⟩ state = _
    rw [step_mov_reg_imm .q .rax 1 live, pc]
    simp [initialized, BitVec.ofNat_add, BitVec.add_assoc]
  have sem1 : X86.step ⟨site.threshold.operation, 4⟩ initialized = compared := by
    change X86.step ⟨.bin .cmp .q (.reg site.lengthRegister) (.imm 56), 4⟩ initialized = _
    rw [step_cmp_reg_imm .q _ 56 (by exact live)]
    simp [initialized, compared, data, Cpu.getReg, Ne.symm notDest, Regs.get_set_ne,
      BitVec.ofNat_add, BitVec.add_assoc]
  have comparedCarry : Cc.b.eval compared.flags = decide (data.toNat < 56) := by
    simp [compared, Cc.eval, Flags.sub, Flags.subCF, Value.uval]
  have endPC : compared.rip + BitVec.ofNat 64 2 + 12 =
      base + BitVec.ofNat 64 (site.scan + 12) := by
    cases site <;> simp [compared, HeaderSite.start, HeaderSite.scan, BitVec.add_assoc]
  have scanPC : compared.rip + BitVec.ofNat 64 2 = base + BitVec.ofNat 64 site.scan := by
    cases site <;> simp [compared, HeaderSite.start, HeaderSite.scan, BitVec.add_assoc]
  have safe : Cc.b.eval compared.flags = true →
      canonical (compared.rip + BitVec.ofNat 64 2 + 12) = true := by
    intro _
    rwa [endPC]
  let afterBranch : Cpu := { compared with
    rip := if data.toNat < 56 then base + BitVec.ofNat 64 (site.scan + 12)
      else base + BitVec.ofNat 64 site.scan }
  have sem2 : X86.step ⟨shortHeaderBranch.operation, 2⟩ compared = afterBranch := by
    change X86.step ⟨.jcc .b 12, 2⟩ compared = _
    rw [step_jcc .b 12 (by exact live) safe, endPC, scanPC, comparedCarry]
    simp [afterBranch]
  have step0 := stepLoaded_of_image image pc (threshold_image site).1 live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 7⟩ && true) = true
      simpa only [pc, Bool.and_true] using f0)
    (by rw [sem0]; exact live)
  have step1 := stepLoaded_of_image (state := initialized) image rfl
    (threshold_image site).2.1 live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + BitVec.ofNat 64 (site.start + 7), 4⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  have step2 := stepLoaded_of_image (state := compared) image rfl
    (threshold_image site).2.2 live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + BitVec.ofNat 64 (site.start + 11), 2⟩ && true) = true
      exact congrArg (fun b => b && true) f2)
    (by rw [sem2]; exact live)
  rw [sem0] at step0
  rw [sem1] at step1
  rw [sem2] at step2
  have constant (reg : GPR) (other : reg ≠ .rax) :
      afterBranch.regs.get reg = state.regs.get reg := by
    change (state.regs.set .rax 1).get reg = _
    exact Regs.get_set_ne _ _ _ _ (Ne.symm other)
  by_cases short : data.toNat < 56
  · have endRip : afterBranch.rip = base + BitVec.ofNat 64 (site.scan + 12) := by simp [afterBranch, short]
    have size : (afterBranch.regs.get .rax).toNat = prefixSize data.toNat := by
      change ((state.regs.set .rax 1).get .rax).toNat = _
      rw [Regs.get_set_same, prefixSize, if_pos short]
      rfl
    obtain ⟨out, tail, finish, result⟩ := continues 3 (by simp) afterBranch endRip rfl live constant size
    refine ⟨out, [observation headerOne 7 state, observation site.threshold 4 initialized,
        observation shortHeaderBranch 2 compared], tail, by simp, (by cases site <;> rfl), ?_, ?_, result⟩
    · cases site <;>
        simp [traceShape, Event.normalized, measureHeaderShape, traceMark, observation, pc,
          initialized, compared, data, short, headerOne, HeaderSite.threshold, shortHeaderBranch] <;> rfl
    · exact runUntilReturn_prepend step0 (.inl (by decide))
        (runUntilReturn_prepend step1 (.inl (by cases site <;> decide))
          (runUntilReturn_prepend step2 (.inl (by decide)) finish))
  · have longRip : afterBranch.rip = base + BitVec.ofNat 64 site.scan := by simp [afterBranch, short]
    have dataEq : afterBranch.regs.get site.lengthRegister = data := constant _ notDest
    have long : 56 ≤ (afterBranch.regs.get site.lengthRegister).toNat := by rw [dataEq]; omega
    have resumeLong (next : Cpu) (nextPC : next.rip = base + BitVec.ofNat 64 (site.scan + 12))
        (sameMem : next.mem = afterBranch.mem) (isLive : next.ms = none)
        (kept : ∀ r, r ≠ .rax → next.regs.get r = afterBranch.regs.get r)
        (size : (next.regs.get .rax).toNat = prefixSize (afterBranch.regs.get site.lengthRegister).toNat) :
        ∃ out tail, runUntilReturn base allowed sequential fuel 0 ((tick + 3) + 3) next =
          some (out, tail) ∧ post out tail := by
      rw [show (tick + 3) + 3 = tick + 6 by omega]
      exact continues 6 (by simp) next nextPC sameMem isLive
        (fun r notRax => (kept r notRax).trans (constant r notRax)) (by simpa only [dataEq] using size)
    obtain ⟨out, extraTrace, tail, extraLen, extraReads, extraShape, longRun, result⟩ :=
      measure_long_header_loaded site (tick := tick + 3) longRip (by exact image) live long
        f3 f4 f5 resumeLong
    refine ⟨out, observation headerOne 7 state :: observation site.threshold 4 initialized ::
      observation shortHeaderBranch 2 compared :: extraTrace, tail, by simp [extraLen], ?_, ?_, ?_, result⟩
    · cases site <;> exact extraReads
    · rw [dataEq] at extraShape
      cases site <;>
        simp [traceShape, Event.normalized, measureHeaderShape, traceMark, observation, pc,
          initialized, compared, data, short, headerOne, HeaderSite.threshold, shortHeaderBranch] at extraShape ⊢ <;>
        exact extraShape
    · rw [show (observation headerOne 7 state :: observation site.threshold 4 initialized ::
        observation shortHeaderBranch 2 compared :: extraTrace).length = 6 by simp [extraLen]]
      exact runUntilReturn_prepend step0 (.inl (by decide))
        (runUntilReturn_prepend step1 (.inl (by cases site <;> decide))
          (runUntilReturn_prepend step2 (.inl (by decide)) longRun))

end Rlp.X86_64
