import RlpProofs.X86_64.Layout
import RlpProofs.X86_64.MeasureTraceShape
import X86.Theorems

namespace Rlp.X86_64

open X86

private def atRegister (register : GPR) (offset : Val := 0) : Ea :=
  { base := some register, disp := offset }

def measurePrefixForms : List (Nat × Form × Nat) := [
  ⟨0x280, .move .q (.reg .r8) (.mem (atRegister .rdi 8)), 4⟩,
  ⟨0x284, .binary .add .q (.reg .r8) (.reg .rdi), 3⟩,
  ⟨0x287, .move .q (.reg .r9) (.mem (atRegister .rdi 16)), 4⟩,
  ⟨0x28b, .move .q (.reg .rax) (.mem (atRegister .rsi 8)), 4⟩,
  ⟨0x28f, .binary .add .q (.reg .rsi) (.reg .rax), 3⟩,
  ⟨0x292, .address .q .rax { index := some .r9, scale := .s8, disp := 8 }, 8⟩,
  ⟨0x29a, .binary .cmp .q (.mem (atRegister .rdx)) (.reg .rax), 3⟩
]

def measurePrefix : List Instr :=
  measurePrefixForms.map fun (_, form, length) => ⟨form.operation, length⟩

theorem measurePrefix_image : measurePrefixForms.all
    (fun (offset, form, length) => decide (imageDecode offset = some (form, length))) = true := by
  decide +kernel

private def prefixGrants (base : Val) (allowed : Access → Bool) :
    List (Nat × Form × Nat) → Cpu → Prop
  | [], _ => True
  | (offset, form, length) :: rest, state =>
    let next := X86.step ⟨form.operation, length⟩ state
    state.rip = base + BitVec.ofNat 64 offset ∧ ImageLoaded base state.mem ∧ state.ms = none ∧
      (observation form length state).accesses.all allowed = true ∧ next.ms = none ∧ form ≠ .ret ∧
      form.depthAfter 0 = 0 ∧ prefixGrants base allowed rest next

private def observedPrefix : List (Nat × Form × Nat) → Cpu → List Event
  | [], _ => []
  | (_, form, length) :: later, state =>
    observation form length state :: observedPrefix later (X86.step ⟨form.operation, length⟩ state)

private theorem observedPrefix_permits {base : Val} {allowed : Access → Bool}
    {steps : List (Nat × Form × Nat)} {s : Cpu}
    (grants : prefixGrants base allowed steps s) :
    ∀ event ∈ observedPrefix steps s, event.accesses.all allowed = true := by
  induction steps generalizing s with
  | nil => simp [observedPrefix]
  | cons row rest ih =>
    obtain ⟨offset, form, length⟩ := row
    obtain ⟨_, _, _, permits, _, _, _, ready⟩ := grants
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact permits
    · exact ih ready event later

private theorem prefix_prepend {base : Val} {allowed : Access → Bool}
    (steps : List (Nat × Form × Nat)) (s : Cpu) (fuel tick : Nat)
    (decoded : steps.all (fun (offset, form, length) =>
      decide (imageDecode offset = some (form, length))) = true)
    (grants : prefixGrants base allowed steps s) {out : Cpu} {tail : List Event}
    (ret : runUntilReturn base allowed sequential fuel 0 (tick + steps.length)
      (X86.run (steps.map fun (_, form, length) => ⟨form.operation, length⟩) s) = some (out, tail)) :
    ∃ headTrace : List Event, headTrace.length = steps.length ∧
      runUntilReturn base allowed sequential (fuel + steps.length) 0 tick s =
        some (out, headTrace ++ tail) ∧ headTrace = observedPrefix steps s := by
  induction steps generalizing s tick with
  | nil => exact ⟨[], rfl, ret, rfl⟩
  | cons entry rest ih =>
    obtain ⟨offset, form, length⟩ := entry
    obtain ⟨pc, loaded, live, permits, nextLive, ordinary, depth, ready⟩ := grants
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at decoded
    have fetched := stepLoaded_of_image loaded pc decoded.1 live permits nextLive
    have index : tick + (rest.length + 1) = tick + 1 + rest.length := by omega
    simp only [List.length_cons, List.map_cons, X86.run, List.foldl_cons] at ret
    rw [index] at ret
    obtain ⟨trace, traceLen, actual, observed⟩ := ih _ (tick + 1) decoded.2 ready ret
    refine ⟨observation form length s :: trace, by simp [traceLen], ?_, by rw [observed]; rfl⟩
    apply runUntilReturn_prepend fetched (.inl ordinary)
    rw [depth]
    exact actual

def measureCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdi + 16)

def measureScratch (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdx)

private theorem step_cmp_word_memory {s : Cpu} {length : Nat} (h : s.ms = none)
    (ea : Ea) (source : GPR) (unlocked : ea.lock = false) :
    X86.step ⟨.bin .cmp .q (.mem ea) (.reg source), length⟩ s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 length)))
          (s.getReg .q source) s.flags,
        rip := s.rip + BitVec.ofNat 64 length } := by
  simp [X86.step, Cpu.stopped, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip,
    wellFormed2, Operand.isMem, h, unlocked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem measurePrefix_grants (base : Val) (allowed : Access → Bool) (s : Cpu)
    (pc : s.rip = base + 0x280) (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (fetch : ∀ row ∈ measurePrefixForms, allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2.2⟩ = true)
    (itemOffset : allowed ⟨.read, s.regs.get .rdi + 8, 8⟩ = true)
    (count : allowed ⟨.read, s.regs.get .rdi + 16, 8⟩ = true)
    (dataOffset : allowed ⟨.read, s.regs.get .rsi + 8, 8⟩ = true)
    (scratch : allowed ⟨.read, s.regs.get .rdx, 8⟩ = true) :
    prefixGrants base allowed measurePrefixForms s ∧
      traceShape (observedPrefix measurePrefixForms s) =
        measurePreludeShape base (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) := by
  let s1 : Cpu := { s with
    regs := s.regs.set .r8 (s.mem.readSize .q (s.regs.get .rdi + 8)), rip := base + 0x284 }
  let s2 : Cpu := { s1 with
    regs := s1.regs.set .r8 (s1.getReg .q .r8 + s1.getReg .q .rdi),
    flags := Flags.add .q (s1.getReg .q .r8) (s1.getReg .q .rdi) s1.flags, rip := base + 0x287 }
  let s3 : Cpu := { s2 with
    regs := s2.regs.set .r9 (s.mem.readSize .q (s.regs.get .rdi + 16)), rip := base + 0x28b }
  let s4 : Cpu := { s3 with
    regs := s3.regs.set .rax (s.mem.readSize .q (s.regs.get .rsi + 8)), rip := base + 0x28f }
  let s5 : Cpu := { s4 with
    regs := s4.regs.set .rsi (s4.getReg .q .rsi + s4.getReg .q .rax),
    flags := Flags.add .q (s4.getReg .q .rsi) (s4.getReg .q .rax) s4.flags, rip := base + 0x292 }
  let s6 : Cpu := { s5 with
    regs := s5.regs.set .rax (s5.regs.get .r9 * 8 + 8), rip := base + 0x29a }
  let s7 : Cpu := { s6 with
    flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) (s6.getReg .q .rax) s6.flags,
    rip := base + 0x29d }
  have step1 : X86.step ⟨.mov .q (.reg .r8) (.mem (atRegister .rdi 8)), 4⟩ s = s1 := by
    rw [step_mov_reg_mem .q .r8 (atRegister .rdi 8) live rfl]
    simp [s1, atRegister, Ea.addr, Ea.offset, Value.writeView, pc, BitVec.add_assoc]
  have step2 : X86.step ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ s1 = s2 := by
    rw [step_add_reg_reg .q .r8 .rdi (by exact live)]
    simp [s2, s1, Flags.addResult, Value.writeView, BitVec.add_assoc]
  have step3 : X86.step ⟨.mov .q (.reg .r9) (.mem (atRegister .rdi 16)), 4⟩ s2 = s3 := by
    rw [step_mov_reg_mem .q .r9 (atRegister .rdi 16) (by exact live) rfl]
    simp [s3, s2, s1, atRegister, Ea.addr, Ea.offset, Value.writeView, Regs.get_set_ne, BitVec.add_assoc]
  have step4 : X86.step ⟨.mov .q (.reg .rax) (.mem (atRegister .rsi 8)), 4⟩ s3 = s4 := by
    rw [step_mov_reg_mem .q .rax (atRegister .rsi 8) (by exact live) rfl]
    simp [s4, s3, s2, s1, atRegister, Ea.addr, Ea.offset, Value.writeView, Regs.get_set_ne, BitVec.add_assoc]
  have step5 : X86.step ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩ s4 = s5 := by
    rw [step_add_reg_reg .q .rsi .rax (by exact live)]
    simp [s5, s4, Flags.addResult, Value.writeView, BitVec.add_assoc]
  have step6 : X86.step ⟨.lea .q .rax { index := some .r9, scale := .s8, disp := 8 }, 8⟩ s5 = s6 := by
    rw [step_lea .q .rax _ (by exact live) rfl]
    simp [s6, s5, Ea.offset, Scale.toVal, Value.writeView, BitVec.add_assoc]
  have step7 : X86.step ⟨.bin .cmp .q (.mem (atRegister .rdx)) (.reg .rax), 3⟩ s6 = s7 := by
    rw [step_cmp_word_memory (by exact live) (atRegister .rdx) .rax rfl]
    simp [s7, s6, s5, s4, s3, s2, s1, atRegister, Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_assoc]
  have addStage (row : Nat × Form × Nat) (rest : List (Nat × Form × Nat)) (st next : Cpu)
      (statePC : st.rip = base + BitVec.ofNat 64 row.1)
      (mem : st.mem = s.mem) (isLive : st.ms = none)
      (enabled : (observation row.2.1 row.2.2 st).accesses.all allowed = true)
      (sem : X86.step ⟨row.2.1.operation, row.2.2⟩ st = next)
      (nextLive : next.ms = none) (ordinary : row.2.1 ≠ .ret) (depth : row.2.1.depthAfter 0 = 0)
      (following : prefixGrants base allowed rest next) :
      prefixGrants base allowed (row :: rest) st := by
    rcases row with ⟨off, form, length⟩
    unfold prefixGrants
    rw [sem]
    exact ⟨statePC, mem ▸ loaded, isLive, enabled, nextLive, ordinary, depth, following⟩
  have f0 := fetch measurePrefixForms[0] (List.getElem_mem (by decide))
  have f1 := fetch measurePrefixForms[1] (List.getElem_mem (by decide))
  have f2 := fetch measurePrefixForms[2] (List.getElem_mem (by decide))
  have f3 := fetch measurePrefixForms[3] (List.getElem_mem (by decide))
  have f4 := fetch measurePrefixForms[4] (List.getElem_mem (by decide))
  have f5 := fetch measurePrefixForms[5] (List.getElem_mem (by decide))
  have f6 := fetch measurePrefixForms[6] (List.getElem_mem (by decide))
  have ready0 : (observation measurePrefixForms[0].2.1 4 s).accesses.all allowed = true := by
    change (allowed ⟨.fetch, s.rip, 4⟩ &&
      (allowed ⟨.read, (atRegister .rdi 8).addr s (s.rip + 4), 8⟩ && true)) = true
    rw [pc, (show allowed ⟨.fetch, base + 0x280, 4⟩ = true from f0)]
    have ea : (atRegister .rdi 8).addr s (base + 0x280 + 4) = s.regs.get .rdi + 8 := by
      simp [atRegister, Ea.addr, Ea.offset]
    rw [ea, itemOffset]
    rfl
  have ready1 : (observation measurePrefixForms[1].2.1 3 s1).accesses.all allowed = true := by
    change (allowed ⟨.fetch, base + 0x284, 3⟩ && true) = true
    exact congrArg (fun x => x && true) f1
  have ready2 : (observation measurePrefixForms[2].2.1 4 s2).accesses.all allowed = true := by
    change (allowed ⟨.fetch, base + 0x287, 4⟩ &&
      (allowed ⟨.read, (atRegister .rdi 16).addr s2 (s2.rip + 4), 8⟩ && true)) = true
    have ea : (atRegister .rdi 16).addr s2 (s2.rip + 4) = s.regs.get .rdi + 16 := by
      simp [s2, s1, atRegister, Ea.addr, Ea.offset, Regs.get_set_ne]
    rw [ea, count, (show allowed ⟨.fetch, base + 0x287, 4⟩ = true from f2)]
    rfl
  have ready3 : (observation measurePrefixForms[3].2.1 4 s3).accesses.all allowed = true := by
    change (allowed ⟨.fetch, base + 0x28b, 4⟩ &&
      (allowed ⟨.read, (atRegister .rsi 8).addr s3 (s3.rip + 4), 8⟩ && true)) = true
    have ea : (atRegister .rsi 8).addr s3 (s3.rip + 4) = s.regs.get .rsi + 8 := by
      simp [s3, s2, s1, atRegister, Ea.addr, Ea.offset, Regs.get_set_ne]
    rw [ea, dataOffset, (show allowed ⟨.fetch, base + 0x28b, 4⟩ = true from f3)]
    rfl
  have ready4 : (observation measurePrefixForms[4].2.1 3 s4).accesses.all allowed = true := by
    change (allowed ⟨.fetch, base + 0x28f, 3⟩ && true) = true
    exact congrArg (fun x => x && true) f4
  have ready5 : (observation measurePrefixForms[5].2.1 8 s5).accesses.all allowed = true := by
    change (allowed ⟨.fetch, base + 0x292, 8⟩ && true) = true
    exact congrArg (fun x => x && true) f5
  have ready6 : (observation measurePrefixForms[6].2.1 3 s6).accesses.all allowed = true := by
    change (allowed ⟨.fetch, base + 0x29a, 3⟩ &&
      (allowed ⟨.read, (atRegister .rdx).addr s6 (s6.rip + 3), 8⟩ && true)) = true
    have ea : (atRegister .rdx).addr s6 (s6.rip + 3) = s.regs.get .rdx := by
      simp [s6, s5, s4, s3, s2, s1, atRegister, Ea.addr, Ea.offset, Regs.get_set_ne]
    rw [ea, scratch, (show allowed ⟨.fetch, base + 0x29a, 3⟩ = true from f6)]
    rfl
  refine ⟨?_, ?_⟩
  · refine addStage measurePrefixForms[0] _ s s1 pc rfl live ready0 step1 live (by decide) rfl ?_
    refine addStage measurePrefixForms[1] _ s1 s2 rfl rfl live ready1 step2 live (by decide) rfl ?_
    refine addStage measurePrefixForms[2] _ s2 s3 rfl rfl live ready2 step3 live (by decide) rfl ?_
    refine addStage measurePrefixForms[3] _ s3 s4 rfl rfl live ready3 step4 live (by decide) rfl ?_
    refine addStage measurePrefixForms[4] _ s4 s5 rfl rfl live ready4 step5 live (by decide) rfl ?_
    refine addStage measurePrefixForms[5] _ s5 s6 rfl rfl live ready5 step6 live (by decide) rfl ?_
    exact addStage measurePrefixForms[6] [] s6 s7 rfl rfl live ready6 step7 live (by decide) rfl trivial
  · simp only [measurePrefixForms, observedPrefix, Form.operation]
    rw [step1, step2, step3, step4, step5, step6]
    simp [traceShape, Event.normalized, measurePreludeShape, traceMark, observation,
      pc, s1, s2, s3, s4, s5, s6, atRegister, Ea.addr, Ea.offset, Regs.get_set_ne]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
/-- The machine instructions that prepare and compare the scratch size use the
actual Items count and Scratch header. This prefix touches no output memory. -/
theorem measure_prefix_cpu (s : Cpu) (live : s.ms = none) :
    let next := X86.run measurePrefix s
    next.rip = s.rip + 29 ∧ next.mem = s.mem ∧ next.ms = none ∧
      next.regs.get .rsp = s.regs.get .rsp ∧
      next.regs.get .r9 = measureCount s ∧
      next.regs.get .rax = measureCount s * 8 + 8 ∧
      next.flags.cf = decide ((measureScratch s).toNat < (measureCount s * 8 + 8).toNat) := by
  simp only [X86.run, measurePrefix, measurePrefixForms, List.map_cons, List.map_nil, Form.operation,
    List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .r8 (atRegister .rdi 8) live rfl]
  rw [step_add_reg_reg .q .r8 .rdi ?_]
  all_goals try exact live
  rw [step_mov_reg_mem .q .r9 (atRegister .rdi 16) ?_ rfl]
  all_goals try exact live
  rw [step_mov_reg_mem .q .rax (atRegister .rsi 8) ?_ rfl]
  all_goals try exact live
  rw [step_add_reg_reg .q .rsi .rax ?_]
  all_goals try exact live
  rw [step_lea _ _ _ ?_ rfl]
  all_goals try exact live
  rw [step_cmp_word_memory ?_ _ _ rfl]
  all_goals try exact live
  simp [atRegister, measureCount, measureScratch, Ea.addr, Ea.offset, Scale.toVal,
    Cpu.getReg, Value.uval, Value.writeView, Flags.sub, Flags.subCF,
    BitVec.add_assoc, Regs.get_set_ne, live] <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
/-- Under the ABI size bound, the hardware carry compares the complete
mathematical scratch requirement with the advertised capacity. -/
theorem measure_prefix_words (s : Cpu) (live : s.ms = none) (count capacity : Nat)
    (items : Rlp.Layout.WordAt s.mem.read (s.regs.get .rdi) 16 count)
    (scratch : Rlp.Layout.WordAt s.mem.read (s.regs.get .rdx) 0 capacity)
    (fits : Rlp.Reference.scratchSize count < 2 ^ 64) :
    (X86.run measurePrefix s).flags.cf = decide (capacity < Rlp.Reference.scratchSize count) := by
  have carry : (X86.run measurePrefix s).flags.cf =
      decide ((measureScratch s).toNat < (measureCount s * 8 + 8).toNat) :=
    (measure_prefix_cpu s live).2.2.2.2.2.2
  have countWord := read_word_at items
  have scratchWord := read_word_at scratch
  change measureCount s = BitVec.ofNat 64 count at countWord
  have capacityWord : measureScratch s = BitVec.ofNat 64 capacity := by
    simpa only [BitVec.add_zero, measureScratch] using scratchWord
  rw [countWord, capacityWord] at carry
  have capacityNat : (BitVec.ofNat 64 capacity).toNat = capacity :=
    by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt scratch.1
  have countNat : (BitVec.ofNat 64 count).toNat = count :=
    by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt items.1
  have required : (BitVec.ofNat 64 count * 8 + 8).toNat = Rlp.Reference.scratchSize count := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, countNat]
    have product : count * 8 < 2 ^ 64 := by
      unfold Rlp.Reference.scratchSize at fits
      omega
    change ((count * 8) % (2 ^ 64) + 8) % (2 ^ 64) = Rlp.Reference.scratchSize count
    rw [Nat.mod_eq_of_lt product]
    have sum : count * 8 + 8 = Rlp.Reference.scratchSize count := by
      unfold Rlp.Reference.scratchSize
      omega
    rw [sum, Nat.mod_eq_of_lt fits]
  rwa [required, capacityNat] at carry

def measureRefusalForms : List (Nat × Form × Nat) := [
  ⟨0x29d, .branch .b 0xae, 6⟩,
  ⟨0x351, .move .d (.reg .rax) (.imm 1), 5⟩,
  ⟨0x356, .ret, 1⟩
]

theorem measureRefusal_image : measureRefusalForms.all
    (fun (offset, form, length) => decide (imageDecode offset = some (form, length))) = true := by
  decide +kernel

/-- The taken scratch-capacity branch returns status one using the caller's
saved link, leaving architectural memory and all non-result registers intact. -/
theorem measure_refusal_tail (s : Cpu) (live : s.ms = none) (carry : s.flags.cf = true)
    (target : canonical (s.rip + 0xb4) = true)
    (returnLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.run (measureRefusalForms.map fun (_, form, length) => ⟨form.operation, length⟩) s =
      { s with
        regs := (s.regs.set .rax 1).set .rsp (s.regs.get .rsp + 8),
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  have checked : Cc.b.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 6 + 0xae) = true := by
    intro _
    simpa [BitVec.add_assoc] using target
  simp only [X86.run, measureRefusalForms, List.map_cons, List.map_nil, Form.operation,
    List.foldl_cons, List.foldl_nil]
  rw [step_jcc .b 0xae live checked]
  rw [step_mov_reg_imm _ _ _ ?_]
  all_goals try exact live
  rw [step_ret_taken ?_ ?_]
  all_goals try exact live
  · simp [Cc.eval, carry, Cpu.setReg, Cpu.readMem, Value.writeView, Regs.get_set_ne] <;> rfl
  · simpa [Cpu.readMem, Regs.get_set_ne] using returnLink

set_option maxRecDepth 10000 in
/-- The fetched capacity refusal has three instructions and reads just the
caller link. The host grants the three code intervals and the link word. -/
theorem measure_refusal_loaded (base : Val) (allowed : Access → Bool) (s : Cpu) (tick : Nat)
    (pc : s.rip = base + 0x29d) (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (carry : s.flags.cf = true)
    (target : canonical (base + 0x351) = true)
    (returnLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (branchGrant : allowed ⟨.fetch, base + 0x29d, 6⟩ = true)
    (statusGrant : allowed ⟨.fetch, base + 0x351, 5⟩ = true)
    (returnGrant : allowed ⟨.fetch, base + 0x356, 1⟩ = true)
    (linkGrant : allowed ⟨.read, s.regs.get .rsp, 8⟩ = true) :
    ∃ trace, runUntilReturn base allowed sequential 3 0 tick s =
      some ({ s with
        regs := (s.regs.set .rax 1).set .rsp (s.regs.get .rsp + 8),
        rip := s.mem.readSize .q (s.regs.get .rsp) }, trace) ∧
      trace.length = 3 ∧
      traceShape trace = traceMark base 0x29d 6 :: measureExitShape base (s.regs.get .rsp) 0x351 5 := by
  let setStatus : Form := .move .d (.reg .rax) (.imm 1)
  let afterBranch : Cpu := { s with rip := base + 0x351 }
  let afterStatus : Cpu := { s with rip := base + 0x356, regs := s.regs.set .rax 1 }
  let finished : Cpu := { s with
    regs := (s.regs.set .rax 1).set .rsp (s.regs.get .rsp + 8),
    rip := s.mem.readSize .q (s.regs.get .rsp) }
  have branchSem : X86.step ⟨(Form.branch .b 0xae).operation, 6⟩ s = afterBranch := by
    have safe : Cc.b.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 6 + 0xae) = true := by
      intro _
      simpa [pc, BitVec.add_assoc] using target
    rw [Form.operation, step_jcc .b 0xae live safe]
    simp [afterBranch, Cc.eval, carry, pc, BitVec.add_assoc]
  have statusSem : X86.step ⟨setStatus.operation, 5⟩ afterBranch = afterStatus := by
    change X86.step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ afterBranch = afterStatus
    rw [step_mov_reg_imm .d .rax 1 (by exact live)]
    simp [afterBranch, afterStatus, Value.writeView, BitVec.add_assoc] <;> rfl
  have retSem : X86.step ⟨Form.ret.operation, 1⟩ afterStatus = finished := by
    change X86.step ⟨.ret, 1⟩ afterStatus = finished
    have safe : canonical (afterStatus.readMem .q (afterStatus.regs.get .rsp)) = true := by
      simpa [afterStatus, Cpu.readMem, Regs.get_set_ne] using returnLink
    rw [step_ret_taken (by exact live) safe]
    simp [afterStatus, finished, Cpu.setReg, Cpu.readMem, Value.writeView, Regs.get_set_ne]
  have branchStep := stepLoaded_of_image (allowed := allowed) loaded pc
    (show imageDecode 0x29d = some (.branch .b 0xae, 6) by decide +kernel) live
    (by
      change (allowed ⟨.fetch, s.rip, 6⟩ && true) = true
      simpa only [pc, Bool.and_true] using branchGrant)
    (by rw [branchSem]; exact live)
  have statusStep := stepLoaded_of_image (allowed := allowed) (state := afterBranch) loaded rfl
    (show imageDecode 0x351 = some (setStatus, 5) by decide +kernel) live
    (by
      change (allowed ⟨.fetch, base + 0x351, 5⟩ && true) = true
      simpa only [Bool.and_true] using statusGrant)
    (by rw [statusSem]; exact live)
  have returnStep := stepLoaded_of_image (allowed := allowed) (state := afterStatus) loaded rfl
    (show imageDecode 0x356 = some (.ret, 1) by decide +kernel) live
    (by
      change (allowed ⟨.fetch, base + 0x356, 1⟩ &&
        (allowed ⟨.read, (s.regs.set .rax 1).get .rsp, 8⟩ && true)) = true
      have stack : (s.regs.set .rax 1).get .rsp = s.regs.get .rsp := by simp [Regs.get_set_ne]
      rw [stack, returnGrant, linkGrant]
      rfl)
    (by rw [retSem]; exact live)
  rw [branchSem] at branchStep
  rw [statusSem] at statusStep
  rw [retSem] at returnStep
  refine ⟨[observation (.branch .b 0xae) 6 s, observation setStatus 5 afterBranch,
    observation .ret 1 afterStatus], ?_, rfl, ?_⟩
  · exact runUntilReturn_prepend branchStep (.inl (by decide))
      (runUntilReturn_prepend statusStep (.inl (by decide)) (runUntilReturn_return returnStep))
  · simp [traceShape, Event.normalized, traceMark, measureExitShape, observation, pc,
      setStatus, afterBranch, afterStatus, Regs.get_set_ne] <;> rfl

/-- The complete ten-instruction execution of `rlp_measure` when scratch
capacity is insufficient. The footprint is the entry code, public headers and
saved link, and the actual run preserves memory. -/
theorem measure_insufficient_loaded (base : Val) (allowed : Access → Bool) (s : Cpu)
    (pc : s.rip = base + 0x280) (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (fetch : ∀ row ∈ measurePrefixForms ++ measureRefusalForms,
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2.2⟩ = true)
    (itemOffset : allowed ⟨.read, s.regs.get .rdi + 8, 8⟩ = true)
    (countGrant : allowed ⟨.read, s.regs.get .rdi + 16, 8⟩ = true)
    (dataOffset : allowed ⟨.read, s.regs.get .rsi + 8, 8⟩ = true)
    (scratchGrant : allowed ⟨.read, s.regs.get .rdx, 8⟩ = true)
    (target : canonical (base + 0x351) = true)
    (returnLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (linkGrant : allowed ⟨.read, s.regs.get .rsp, 8⟩ = true)
    (count capacity : Nat)
    (items : Rlp.Layout.WordAt s.mem.read (s.regs.get .rdi) 16 count)
    (scratch : Rlp.Layout.WordAt s.mem.read (s.regs.get .rdx) 0 capacity)
    (fits : Rlp.Reference.scratchSize count < 2 ^ 64)
    (insufficient : capacity < Rlp.Reference.scratchSize count) :
    ∃ out trace, runUntilReturn base allowed sequential 10 0 0 s = some (out, trace) ∧
      out.regs.get .rax = 1 ∧ out.regs.get .rsp = s.regs.get .rsp + 8 ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.mem = s.mem ∧
      out.ms = none ∧ trace.length = 10 ∧
      traceShape trace = measurePreludeShape base (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) ++
        traceMark base 0x29d 6 :: measureExitShape base (s.regs.get .rsp) 0x351 5 := by
  let afterPrefix := X86.run measurePrefix s
  have prelude := measure_prefix_cpu s live
  obtain ⟨prefixPC, prefixMem, prefixLive, prefixSP, _, _, _⟩ := prelude
  have postPC : afterPrefix.rip = base + 0x29d := by
    change (X86.run measurePrefix s).rip = _
    rw [prefixPC, pc, BitVec.add_assoc]
    rfl
  have carry : afterPrefix.flags.cf = true := by
    change (X86.run measurePrefix s).flags.cf = true
    rw [measure_prefix_words s live count capacity items scratch fits, decide_eq_true_eq]
    exact insufficient
  have postLink : canonical (afterPrefix.mem.readSize .q (afterPrefix.regs.get .rsp)) = true := by
    change canonical ((X86.run measurePrefix s).mem.readSize .q
      ((X86.run measurePrefix s).regs.get .rsp)) = true
    rw [prefixMem, prefixSP]
    exact returnLink
  have stackGrant : allowed ⟨.read, afterPrefix.regs.get .rsp, 8⟩ = true := by
    change allowed ⟨.read, (X86.run measurePrefix s).regs.get .rsp, 8⟩ = true
    rwa [prefixSP]
  have tailFetch (index : Nat) (bound : index < measureRefusalForms.length) :=
    fetch measureRefusalForms[index] (List.mem_append_right _ (List.getElem_mem bound))
  obtain ⟨tail, ret, tailLength, tailShape⟩ := measure_refusal_loaded base allowed afterPrefix 7 postPC
    (prefixMem ▸ loaded) prefixLive carry target postLink
    (tailFetch 0 (by decide)) (tailFetch 1 (by decide)) (tailFetch 2 (by decide)) stackGrant
  obtain ⟨grants, canonicalPrelude⟩ := measurePrefix_grants base allowed s pc loaded live
    (fun row mem => fetch row (List.mem_append_left _ mem)) itemOffset countGrant dataOffset scratchGrant
  obtain ⟨leading, countLeading, actual, observed⟩ :=
    prefix_prepend measurePrefixForms s 3 0 measurePrefix_image grants ret
  refine ⟨_, leading ++ tail, actual, ?_, ?_, ?_, prefixMem, prefixLive, ?_, ?_⟩
  · simp [Regs.get_set_ne]
  · change ((afterPrefix.regs.set .rax 1).set .rsp (afterPrefix.regs.get .rsp + 8)).get .rsp =
      s.regs.get .rsp + 8
    rw [Regs.get_set_same]
    exact congrArg (fun x => x + 8) prefixSP
  · change (X86.run measurePrefix s).mem.readSize .q
      ((X86.run measurePrefix s).regs.get .rsp) = _
    rw [prefixMem, prefixSP]
  · rw [List.length_append, countLeading, tailLength]
    rfl
  · rw [traceShape_append, observed, canonicalPrelude, tailShape, prefixSP]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
/-- The loaded measure prologue obtains the two table bases from header data,
preserves RDX, and updates only the listed caller-saved registers. -/
theorem measure_prefix_inputs (s : Cpu) (live : s.ms = none)
    (reg : GPR) (keptR8 : reg ≠ .r8) (keptR9 : reg ≠ .r9)
    (keptRax : reg ≠ .rax) (keptRsi : reg ≠ .rsi) :
    let next := X86.run measurePrefix s
    next.regs.get .r8 = s.mem.readSize .q (s.regs.get .rdi + 8) + s.regs.get .rdi ∧
      next.regs.get .rsi = s.regs.get .rsi + s.mem.readSize .q (s.regs.get .rsi + 8) ∧
      next.regs.get reg = s.regs.get reg ∧ next.flags.df = s.flags.df := by
  simp only [X86.run, measurePrefix, measurePrefixForms, List.map_cons, List.map_nil, Form.operation,
    List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .r8 (atRegister .rdi 8) live rfl]
  rw [step_add_reg_reg .q .r8 .rdi ?_]
  all_goals try exact live
  rw [step_mov_reg_mem .q .r9 (atRegister .rdi 16) ?_ rfl]
  all_goals try exact live
  rw [step_mov_reg_mem .q .rax (atRegister .rsi 8) ?_ rfl]
  all_goals try exact live
  rw [step_add_reg_reg .q .rsi .rax ?_]
  all_goals try exact live
  rw [step_lea _ _ _ ?_ rfl]
  all_goals try exact live
  rw [step_cmp_word_memory ?_ _ _ rfl]
  all_goals try exact live
  simp [atRegister, Ea.addr, Ea.offset,
    Cpu.getReg, Flags.addResult, Value.writeView, Flags.sub, Flags.add, Flags.fromResult,
    Regs.get_set_ne, Ne.symm keptR8, Ne.symm keptR9, Ne.symm keptRax, Ne.symm keptRsi] <;> rfl

/-- The seven fetched entry instructions precede any returning execution
started at the actual post-comparison state. -/
def measurePrefixReads (state : Cpu) : List Val :=
  (Access.mk .read (state.regs.get .rdi + 8) 8).addresses ++
  (Access.mk .read (state.regs.get .rdi + 16) 8).addresses ++
  (Access.mk .read (state.regs.get .rsi + 8) 8).addresses ++
  (Access.mk .read (state.regs.get .rdx) 8).addresses

private def prefixReadPolicy (state : Cpu) (access : Access) : Bool :=
  if access.kind = .read then access.addresses.all (fun addr => decide (addr ∈ measurePrefixReads state))
  else true

private theorem prefix_read_scope {base : Val} {state : Cpu}
    (pc : state.rip = base + 0x280) (loaded : ImageLoaded base state.mem) (live : state.ms = none) :
    ∀ addr ∈ traceReads (observedPrefix measurePrefixForms state), addr ∈ measurePrefixReads state := by
  have permitted := measurePrefix_grants base (prefixReadPolicy state) state pc loaded live
    (fun _ _ => rfl)
    (List.all_eq_true.mpr (fun a member => decide_eq_true_eq.mpr (by
      simp only [measurePrefixReads, List.mem_append]
      exact .inl (.inl (.inl member)))))
    (List.all_eq_true.mpr (fun a member => decide_eq_true_eq.mpr (by
      simp only [measurePrefixReads, List.mem_append]
      exact .inl (.inl (.inr member)))))
    (List.all_eq_true.mpr (fun a member => decide_eq_true_eq.mpr (by
      simp only [measurePrefixReads, List.mem_append]
      exact .inl (.inr member))))
    (List.all_eq_true.mpr (fun a member => decide_eq_true_eq.mpr (by
      simp only [measurePrefixReads, List.mem_append]
      exact .inr member)))
  intro addr read
  obtain ⟨event, member, read⟩ := List.mem_flatMap.mp read
  change addr ∈ (event.accesses.filter (fun access => decide (access.kind = .read))).flatMap Access.addresses at read
  obtain ⟨access, used, lane⟩ := List.mem_flatMap.mp read
  obtain ⟨inside, kind⟩ := List.mem_filter.mp used
  have allow := List.all_eq_true.mp (observedPrefix_permits permitted.1 event member) access inside
  simp only [prefixReadPolicy, if_pos (decide_eq_true_eq.mp kind)] at allow
  exact decide_eq_true_eq.mp (List.all_eq_true.mp allow addr lane)

theorem measure_prefix_loaded (base : Val) (allowed : Access → Bool) (s : Cpu)
    (fuel tick : Nat) {post : Cpu → List Event → Prop}
    (pc : s.rip = base + 0x280) (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (fetch : ∀ row ∈ measurePrefixForms,
      allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2.2⟩ = true)
    (itemOffset : allowed ⟨.read, s.regs.get .rdi + 8, 8⟩ = true)
    (count : allowed ⟨.read, s.regs.get .rdi + 16, 8⟩ = true)
    (dataOffset : allowed ⟨.read, s.regs.get .rsi + 8, 8⟩ = true)
    (scratch : allowed ⟨.read, s.regs.get .rdx, 8⟩ = true)
    (continues : ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 7)
      (X86.run measurePrefix s) = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 7 ∧
      (∀ addr ∈ traceReads leading, addr ∈ measurePrefixReads s) ∧
      traceShape leading = measurePreludeShape base (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) ∧
      runUntilReturn base allowed sequential (fuel + 7) 0 tick s = some (out, leading ++ tail) ∧
      post out tail := by
  obtain ⟨out, tail, ret, result⟩ := continues
  obtain ⟨grants, canonicalPrelude⟩ := measurePrefix_grants base allowed s pc loaded live fetch itemOffset count dataOffset scratch
  obtain ⟨leading, countLeading, actual, observed⟩ :=
    prefix_prepend measurePrefixForms s fuel tick measurePrefix_image grants ret
  exact ⟨out, leading, tail, countLeading, observed.symm ▸ prefix_read_scope pc loaded live, observed.symm ▸ canonicalPrelude, actual, result⟩

end Rlp.X86_64
