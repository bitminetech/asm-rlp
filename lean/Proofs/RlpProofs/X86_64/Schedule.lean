import RlpProofs.X86_64.Native
import X86.Theorems

namespace Rlp.X86_64

open X86 Crypto.Baseline

/-- Two memory representations can differ outside the call's borrow. -/
def SameBytes (protectedAddresses : Val → Prop) (left right : Mem) : Prop :=
  ∀ address, protectedAddresses address → left.read address = right.read address

/-- The hardware state stripped of its byte-memory representation. -/
def coreState (state : Cpu) : Cpu := { state with mem := .empty }

def AccessWithin (protectedAddresses : Val → Prop) (event : Event) : Prop :=
  ∀ access ∈ event.accesses, ∀ lane < access.length,
    protectedAddresses (access.address + BitVec.ofNat 64 lane)

private theorem read_word_local {kept : Val → Prop} {mem other : Mem}
    (agrees : SameBytes kept mem other) (size : Size) (address : Val)
    (region : ∀ lane < size.bytes, kept (address + BitVec.ofNat 64 lane)) :
    mem.readSize size address = other.readSize size address :=
  Mem.readN_congr mem other address size.bytes (fun lane bound => agrees _ (region lane bound))

private theorem ea_mem (state : Cpu) (mem : Mem) (ea : Ea) (next : Val) :
    ea.addr { state with mem := mem } next = ea.addr state next := by
  unfold Ea.addr Ea.offset
  split <;> rfl

private theorem read_operand_local {kept : Val → Prop} {state : Cpu} {other : Mem}
    (agrees : SameBytes kept state.mem other) (size : Size) (next : Val) (operand : Operand)
    (region : ∀ ea, operand = .mem ea →
      ∀ lane < size.bytes, kept (ea.addr state next + BitVec.ofNat 64 lane)) :
    state.readOperand size next operand = ({state with mem := other} : Cpu).readOperand size next operand := by
  cases operand
  · rfl
  · rename_i ea
    simp only [Cpu.readOperand, Cpu.readMem, ea_mem]
    exact read_word_local agrees size (ea.addr state next) (region ea rfl)
  · rfl

/-- Address observations come from decoded operands and registers, so an
arbitrary memory replacement cannot change the memory-address part. -/
theorem accesses_replace_memory (form : Form) (length : Nat) (state : Cpu) (mem : Mem) :
    form.accesses length {state with mem := mem} = form.accesses length state := by
  cases form <;> rfl

/-- Actual timing operands are preserved together with the fetched and data
addresses when memory outside the observed footprint changes. -/
theorem observation_local {kept : Val → Prop} {state : Cpu} {other : Mem}
    (agrees : SameBytes kept state.mem other) (form : Form) (length : Nat)
    (region : AccessWithin kept (observation form length state)) :
    observation form length {state with mem := other} = observation form length state := by
  have access := accesses_replace_memory form length state other
  cases form with
  | scan size dst src =>
    have operand : state.readOperand size (state.rip + BitVec.ofNat 64 length) src =
        ({state with mem := other} : Cpu).readOperand size (state.rip + BitVec.ofNat 64 length) src := by
      apply read_operand_local agrees
      intro ea eq lane bound
      subst src
      apply region ⟨.read, ea.addr state (state.rip + BitVec.ofNat 64 length), size.bytes⟩
      · change _ ∈ [_, _]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact bound
    simp only [observation, access]
    rw [← operand]
  | shift kind size dst amount =>
    cases amount with
    | imm8 _ => rfl
    | cl =>
      have operand : state.readOperand size (state.rip + BitVec.ofNat 64 length) dst =
          ({state with mem := other} : Cpu).readOperand size (state.rip + BitVec.ofNat 64 length) dst := by
        apply read_operand_local agrees
        intro ea eq lane bound
        subst dst
        apply region ⟨.read, ea.addr state (state.rip + BitVec.ofNat 64 length), size.bytes⟩
        · change _ ∈ [_, _, _]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact bound
      simp only [observation, access]
      rw [← operand]
      rfl
  | _ => rfl

theorem sameBytes_writeN {kept : Val → Prop} {left right : Mem}
    (agrees : SameBytes kept left right) (base value : Val) (count : Nat) :
    SameBytes kept (left.writeN base value count) (right.writeN base value count) := by
  induction count generalizing left right base value with
  | zero => exact agrees
  | succ n ih =>
    apply ih
    intro address addressKept
    by_cases atStore : address = base
    · subst address
      simp
    · simp only [Mem.read_write_ne _ _ _ _ atStore]
      exact agrees address addressKept

private theorem readBytes_local {kept : Val → Prop} {left right : Mem} {base : Val} {length : Nat}
    (agrees : SameBytes kept left right)
    (inside : ∀ i < length, kept (base + BitVec.ofNat 64 i)) :
    readBytes left base length = readBytes right base length := by
  apply Array.ext
  · simp [readBytes]
  · intro i bound _
    simp only [readBytes, Array.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    exact agrees _ (inside i (by simpa [readBytes] using bound))

/-- A successful fetch reads exactly the length certified for its linked site.
Replacing bytes outside that fetch leaves the actual decode result intact. -/
theorem fetchForm_local {kept : Val → Prop} {base : Val} {state : Cpu} {other : Mem}
    {form : Form} {length : Nat} (agrees : SameBytes kept state.mem other)
    (decoded : fetchForm base state = some (form, length))
    (inside : ∀ i < length, kept (state.rip + BitVec.ofNat 64 i)) :
    fetchForm base {state with mem := other} = some (form, length) := by
  have raw := decoded
  unfold fetchForm at raw
  cases located : siteAt (state.rip - base).toNat with
  | none =>
    rw [located] at raw
    contradiction
  | some site =>
    rw [located] at raw
    change (do
      guard (readBytes state.mem state.rip site.length == site.bytes)
      decodeForm (readBytes state.mem state.rip site.length) 0) = _ at raw
    by_cases known : readBytes state.mem state.rip site.length = site.bytes
    · have dec : decodeForm site.bytes 0 = some (form, length) := by
        simpa only [known, beq_self_eq_true, guard, if_true, Bind.bind, Option.bind] using raw
      have member : site ∈ sites := List.mem_of_find?_eq_some located
      obtain ⟨r, _, belongs⟩ := List.mem_flatMap.mp member
      obtain ⟨_, _, f, certified, _⟩ := site_checked belongs
      have same : site.length = length := congrArg Prod.snd (Option.some.inj (certified.symm.trans dec))
      have bytes : readBytes other state.rip site.length = site.bytes := by
        rw [← (readBytes_local agrees (same.symm ▸ inside)), known]
      unfold fetchForm
      change (do
        let locatedSite ← siteAt (state.rip - base).toNat
        let actual := readBytes other state.rip locatedSite.length
        guard (actual == locatedSite.bytes)
        decodeForm actual 0) = _
      rw [located]
      simpa only [bytes, beq_self_eq_true, guard, if_true, Bind.bind, Option.bind] using dec
    · have rejects : (readBytes state.mem state.rip site.length == site.bytes) = false :=
        beq_eq_false_iff_ne.mpr known
      simp [rejects, guard, Bind.bind, Option.bind] at raw

/-- CPU endpoints agree in every non-memory component and on every
borrowed byte. -/
def CpuAgrees (kept : Val → Prop) (left right : Cpu) : Prop :=
  coreState left = coreState right ∧ SameBytes kept left.mem right.mem

private theorem halt_local {kept : Val → Prop} (state : Cpu) (other : Mem)
    (agrees : SameBytes kept state.mem other) (error : MsErr) :
    CpuAgrees kept (state.halt error) (({state with mem := other} : Cpu).halt error) := by
  cases live : state.ms <;> simp only [Cpu.halt, live]
  all_goals exact ⟨by simp [coreState, Cpu.setRip, live], agrees⟩

private theorem finish_operand_write {kept : Val → Prop} (state : Cpu) (other : Mem)
    (agrees : SameBytes kept state.mem other) (size : Size) (next : Val) (dst : Operand) (value : Val) :
    CpuAgrees kept ((state.writeOperand size next dst value).setRip next)
      ((({state with mem := other} : Cpu).writeOperand size next dst value).setRip next) := by
  cases dst with
  | reg register high => exact ⟨rfl, agrees⟩
  | imm imm =>
    cases live : state.ms <;> simp only [Cpu.writeOperand, Cpu.halt, live]
    all_goals exact ⟨by simp [coreState, Cpu.setRip, live], agrees⟩
  | mem ea =>
    refine ⟨rfl, ?_⟩
    simp only [Cpu.writeOperand, Cpu.writeMem, ea_mem, Cpu.setRip, Mem.writeSize]
    exact sameBytes_writeN agrees (ea.addr state next) value size.bytes

private theorem operand_covered {kept : Val → Prop} {state : Cpu} {other : Mem}
    {form : Form} {length : Nat} (agrees : SameBytes kept state.mem other)
    (covered : AccessWithin kept (observation form length state)) (size : Size) (op : Operand)
    (reads : ∀ ea, op = .mem ea →
      (⟨.read, ea.addr state (state.rip + BitVec.ofNat 64 length), size.bytes⟩ : Access) ∈
        (observation form length state).accesses) :
    ({state with mem := other} : Cpu).readOperand size (state.rip + BitVec.ofNat 64 length) op =
      state.readOperand size (state.rip + BitVec.ofNat 64 length) op :=
  (read_operand_local agrees size _ op (fun ea same lane small =>
    covered _ (reads ea same) lane small)).symm

private theorem move_reads (state : Cpu) (length : Nat) (size : Size) (dst : Operand) (ea : Ea) :
    (⟨.read, ea.addr state (state.rip + BitVec.ofNat 64 length), size.bytes⟩ : Access) ∈
      (observation (.move size dst (.mem ea)) length state).accesses := by
  exact List.mem_cons_of_mem _ List.mem_cons_self

set_option maxRecDepth 10000 in
theorem move_local {kept : Val → Prop} {state : Cpu} {other : Mem}
    (agrees : SameBytes kept state.mem other) (size : Size) (dst src : Operand) (length : Nat)
    (covered : AccessWithin kept (observation (.move size dst src) length state)) :
    CpuAgrees kept (X86.step ⟨.mov size dst src, length⟩ state)
      (X86.step ⟨.mov size dst src, length⟩ {state with mem := other}) := by
  let next := state.rip + BitVec.ofNat 64 length
  have source : ({state with mem := other} : Cpu).readOperand size next src =
      state.readOperand size next src := by
    apply operand_covered agrees covered
    intro ea srcMem
    rw [srcMem]
    exact move_reads state length size dst ea
  by_cases stopped : state.stopped = true
  · have stopOther : ({state with mem := other} : Cpu).stopped = true := stopped
    simp only [X86.step, stopped, stopOther, if_true]
    exact ⟨rfl, agrees⟩
  · have live : state.stopped = false := by cases mark : state.stopped <;> simp_all
    have liveOther : ({state with mem := other} : Cpu).stopped = false := live
    simp only [X86.step, live, liveOther, Bool.false_eq_true, if_false]
    by_cases banned : (Op.mov size dst src).lockIllegal = true
    · simp only [banned, if_true]
      exact halt_local state other agrees _
    · simp only [banned, if_false]
      by_cases invalid : (!wellFormed2 dst src) = true
      · simp only [invalid, if_true]
        exact halt_local state other agrees _
      · simp only [invalid, if_false]
        change CpuAgrees kept (_ : Cpu) ((({state with mem := other} : Cpu).writeOperand
          size next dst (({state with mem := other} : Cpu).readOperand size next src)).setRip next)
        rw [source]
        exact finish_operand_write state other agrees size next dst _

private theorem binary_reads_left (state : Cpu) (length : Nat) (kind : BinKind) (size : Size)
    (src : Operand) (ea : Ea) :
    (⟨.read, ea.addr state (state.rip + BitVec.ofNat 64 length), size.bytes⟩ : Access) ∈
      (observation (.binary kind size (.mem ea) src) length state).accesses := by
  exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem binary_reads_right (state : Cpu) (length : Nat) (kind : BinKind) (size : Size)
    (dst : Operand) (ea : Ea) :
    (⟨.read, ea.addr state (state.rip + BitVec.ofNat 64 length), size.bytes⟩ : Access) ∈
      (observation (.binary kind size dst (.mem ea)) length state).accesses := by
  cases dst
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ List.mem_cons_self

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem binary_local {kept : Val → Prop} {state : Cpu} {other : Mem}
    (agrees : SameBytes kept state.mem other) (kind : BinKind) (size : Size) (dst src : Operand) (length : Nat)
    (covered : AccessWithin kept (observation (.binary kind size dst src) length state)) :
    CpuAgrees kept (X86.step ⟨.bin kind size dst src, length⟩ state)
      (X86.step ⟨.bin kind size dst src, length⟩ {state with mem := other}) := by
  have source := operand_covered agrees covered size src (fun ea eq => by
    subst src
    exact binary_reads_right state length kind size dst ea)
  have dest := operand_covered agrees covered size dst (fun ea eq => by
    subst dst
    exact binary_reads_left state length kind size src ea)
  by_cases stopped : state.stopped = true
  · have stopOther : ({state with mem := other} : Cpu).stopped = true := stopped
    simp only [X86.step, stopped, stopOther, if_true]
    exact ⟨rfl, agrees⟩
  · have live : state.stopped = false := by cases mark : state.stopped <;> simp_all
    have liveOther : ({state with mem := other} : Cpu).stopped = false := live
    simp only [X86.step, live, liveOther, Bool.false_eq_true, if_false]
    by_cases banned : (Op.bin kind size dst src).lockIllegal = true
    · simp only [banned, if_true]
      exact halt_local state other agrees _
    · simp only [banned, if_false]
      by_cases invalid : (!wellFormed2 dst src) = true
      · simp only [invalid, if_true]
        exact halt_local state other agrees _
      · simp only [invalid, if_false]
        simp only [source, dest]
        cases kind <;> simp only [Bool.false_eq_true, if_false]
        all_goals first
          | exact ⟨rfl, agrees⟩
          | apply finish_operand_write
            exact agrees

private theorem checked_rip_local {kept : Val → Prop} (state : Cpu) (other : Mem)
    (agrees : SameBytes kept state.mem other) (target : Val) :
    CpuAgrees kept (state.setRipChecked target) (({state with mem := other} : Cpu).setRipChecked target) := by
  by_cases safe : canonical target = true
  · simp only [Cpu.setRipChecked, safe, if_true]
    exact ⟨rfl, agrees⟩
  · simp only [Cpu.setRipChecked, safe, if_false]
    exact halt_local state other agrees _

private theorem push_local {kept : Val → Prop} (state : Cpu) (other : Mem)
    (agrees : SameBytes kept state.mem other) (value next : Val) :
    CpuAgrees kept ((state.push .q value).setRip next)
      ((({state with mem := other} : Cpu).push .q value).setRip next) := by
  exact ⟨rfl, sameBytes_writeN agrees _ _ _⟩

private theorem undefBit_replace (state : Cpu) (other : Mem) :
    ({state with mem := other} : Cpu).undefBit =
      (state.undefBit.1, {state.undefBit.2 with mem := other}) := rfl

private theorem flags_replace (state : Cpu) (other : Mem) (flags : Flags) :
    ({state with mem := other} : Cpu).setFlags flags = {state.setFlags flags with mem := other} := rfl

private theorem register_replace (state : Cpu) (other : Mem) (size : Size) (register : GPR) (value : Val) :
    ({state with mem := other} : Cpu).setReg size register value =
      {state.setReg size register value with mem := other} := rfl

private theorem pc_replace (state : Cpu) (other : Mem) (pc : Val) :
    ({state with mem := other} : Cpu).setRip pc = {state.setRip pc with mem := other} := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem scan_local {kept : Val → Prop} (state : Cpu) (other : Mem)
    (agrees : SameBytes kept state.mem other) (size : Size) (dst : GPR) (value next : Val) :
    CpuAgrees kept (bitScanStep true size dst value next state)
      (bitScanStep true size dst value next {state with mem := other}) := by
  have replaced : bitScanStep true size dst value next {state with mem := other} =
      {bitScanStep true size dst value next state with mem := other} := by
    by_cases zero : Value.isZero size value = true <;>
      simp only [bitScanStep, zero, Bool.false_eq_true, if_true, if_false, undefBit_replace, flags_replace,
        register_replace, pc_replace]
  rw [replaced]
  refine ⟨rfl, ?_⟩
  simpa only [bitScanStep_mem] using agrees

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Every form admitted by the linked x86 decoder preserves the agreement of
registers and borrowed bytes when the observed footprint is held fixed. -/
theorem instruction_locality {kept : Val → Prop} {state : Cpu} {other : Mem}
    (agrees : SameBytes kept state.mem other) (form : Form) (length : Nat)
    (live : state.stopped = false) (valid : form.operation.lockIllegal = false)
    (covered : AccessWithin kept (observation form length state)) :
    CpuAgrees kept (X86.step ⟨form.operation, length⟩ state)
      (X86.step ⟨form.operation, length⟩ {state with mem := other}) := by
  let next := state.rip + BitVec.ofNat 64 length
  have liveOther : ({state with mem := other} : Cpu).stopped = false := live
  cases form with
  | move size dst src =>
    exact move_local agrees size dst src length covered
  | binary kind size dst src =>
    exact binary_local agrees kind size dst src length covered
  | zeroByte size dst src =>
    have source := operand_covered agrees covered .b src (fun ea eq => by
      subst src
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false, source]
    exact ⟨rfl, agrees⟩
  | address size dst ea =>
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false]
    exact ⟨rfl, agrees⟩
  | push src =>
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false, Cpu.readOperand]
    exact push_local state other agrees _ _
  | pop dst =>
    have word : state.mem.readSize .q (state.regs.get .rsp) = other.readSize .q (state.regs.get .rsp) := by
      apply read_word_local agrees
      intro lane inside
      exact covered ⟨.read, state.regs.get .rsp, 8⟩ (by exact List.mem_cons_of_mem _ List.mem_cons_self) lane inside
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false,
      Cpu.popValue, Cpu.readMem, Cpu.writeOperand]
    have sameWord : ({state with mem := other} : Cpu).mem.readSize .q
        (({state with mem := other} : Cpu).regs.get .rsp) = _ := word.symm
    simp only [sameWord]
    exact ⟨rfl, agrees⟩
  | count inc size dst =>
    have source := operand_covered agrees covered size dst (fun ea eq => by
      subst dst
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    cases inc <;> simp only [Form.operation, Bool.false_eq_true, if_false, if_true] at valid
    all_goals
      simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false, if_true, source]
      apply finish_operand_write
      exact agrees
  | shift kind size dst amount =>
    have source := operand_covered agrees covered size dst (fun ea eq => by
      subst dst
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Form.operation] at valid
    have sameCount : ({state with mem := other} : Cpu).getReg .b .rcx = state.getReg .b .rcx := rfl
    cases amount <;>
      simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false,
        source, sameCount]
    all_goals
      split <;> rename_i countZero <;> try simp only [countZero, if_true, if_false]
      all_goals apply finish_operand_write <;> exact agrees
  | scan size dst src =>
    have source := operand_covered agrees covered size src (fun ea eq => by
      subst src
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false, source]
    by_cases malformed : (!bitcntEncodable .bsr size) = true
    · simp only [malformed, if_true]
      exact halt_local state other agrees _
    · simp only [malformed, if_false]
      exact scan_local state other agrees size dst _ next
  | conditionalMove condition size dst src =>
    have source := operand_covered agrees covered size src (fun ea eq => by
      subst src
      exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false, source]
    exact ⟨rfl, agrees⟩
  | call relative =>
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false]
    by_cases safe : canonical (next + relative) = true
    · simp only [next, safe, if_true]
      exact push_local state other agrees next (next + relative)
    · have safety : canonical (state.rip + BitVec.ofNat 64 length + relative) ≠ true := safe
      simp only [safety, if_false]
      exact halt_local state other agrees _
  | jump relative =>
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false]
    exact checked_rip_local state other agrees (next + relative)
  | branch condition relative =>
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false]
    by_cases taken : condition.eval state.flags = true
    · simp only [taken, if_true]
      exact checked_rip_local state other agrees (next + relative)
    · simp only [taken, if_false]
      exact ⟨rfl, agrees⟩
  | ret =>
    have word : state.mem.readSize .q (state.regs.get .rsp) = other.readSize .q (state.regs.get .rsp) := by
      apply read_word_local agrees
      intro lane inside
      exact covered ⟨.read, state.regs.get .rsp, 8⟩ (by exact List.mem_cons_of_mem _ List.mem_cons_self) lane inside
    have sameWord : ({state with mem := other} : Cpu).mem.readSize .q
        (({state with mem := other} : Cpu).regs.get .rsp) = _ := word.symm
    simp only [Form.operation] at valid
    simp only [Form.operation, X86.step, live, liveOther, valid, Bool.false_eq_true, if_false, Cpu.readMem, sameWord]
    by_cases safe : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true
    · simp only [safe, if_true]
      exact ⟨rfl, agrees⟩
    · simp only [safe, if_false]
      exact halt_local state other agrees _

theorem stepLoaded_facts {base : Val} {allowed : Access → Bool} {state next : Cpu}
    {form : Form} {event : Event} (actual : stepLoaded base allowed state = some (form, event, next)) :
    ∃ length, fetchForm base state = some (form, length) ∧
      event = observation form length state ∧
      event.accesses.all allowed = true ∧
      state.stopped = false ∧ next.stopped = false ∧
      X86.step ⟨form.operation, length⟩ state = next := by
  cases live : state.stopped with
  | true =>
    simp only [stepLoaded, live, Bool.not_true, guard, if_false, Bind.bind, Option.bind] at actual
    contradiction
  | false =>
    cases fetched : fetchForm base state with
    | none =>
      simp only [stepLoaded, live, Bool.not_false, guard, if_true, Bind.bind, Option.bind, fetched] at actual
      contradiction
    | some decoded =>
      obtain ⟨operation, length⟩ := decoded
      simp only [stepLoaded, live, Bool.not_false, guard, if_true, Bind.bind, Option.bind, fetched] at actual
      cases permission : (observation operation length state).accesses.all allowed
      · simp only [permission, Bool.false_eq_true, if_false, failure] at actual
        contradiction
      · cases after : (X86.step ⟨operation.operation, length⟩ state).stopped
        · simp only [permission, after, Bool.not_false, if_true, pure, Option.some.injEq, Prod.mk.injEq] at actual
          obtain ⟨rfl, rfl, rfl⟩ := actual
          exact ⟨length, rfl, rfl, permission, rfl, after, rfl⟩
        · simp only [permission, after, Bool.not_true, Bool.false_eq_true, if_true, if_false, pure, failure] at actual
          contradiction

private theorem lock_allowed {state next : Cpu} {i : Instr}
    (live : state.stopped = false) (kept : next.stopped = false)
    (step : X86.step i state = next) : i.op.lockIllegal = false := by
  have running : state.ms = none := by
    cases halt : state.ms
    · rfl
    · simp [Cpu.stopped, halt] at live
  cases banned : i.op.lockIllegal
  · rfl
  · have halted : X86.step i state =
        state.halt (.byDesign "lock prefix on a form the SDM does not permit it on (#UD)") := by
      simp only [X86.step, live, banned, Bool.false_eq_true, if_true, if_false]
    rw [← step, halted] at kept
    simp [Cpu.halt, running, Cpu.stopped] at kept

private theorem replace_core {state other : Cpu} (same : coreState state = coreState other) :
    ({state with mem := other.mem} : Cpu) = other := by
  have transplanted := congrArg (fun s : Cpu => ({ s with mem := other.mem } : Cpu)) same
  cases state
  cases other
  exact transplanted

/-- A completed serial retirement can be replayed after changes outside the
borrowed footprint, with the same event and corresponding successor state. -/
theorem stepLoaded_replay {kept : Val → Prop} {base : Val} {allowed : Access → Bool}
    {state other next : Cpu} {form : Form} {event : Event}
    (step : stepLoaded base allowed state = some (form, event, next))
    (agree : CpuAgrees kept state other) (covered : AccessWithin kept event) :
    ∃ changed, stepLoaded base allowed other = some (form, event, changed) ∧ CpuAgrees kept next changed := by
  obtain ⟨length, decoded, observationEq, enabled, live, successorLive, sem⟩ := stepLoaded_facts step
  let changed := X86.step ⟨form.operation, length⟩ other
  have swapped := replace_core agree.1
  have cover : AccessWithin kept (observation form length state) := observationEq ▸ covered
  have fetch : fetchForm base other = some (form, length) := by
    rw [← swapped]
    exact fetchForm_local agree.2 decoded (fun i small => cover _ List.mem_cons_self i small)
  have eventEq : observation form length other = event := by
    rw [← swapped, observation_local agree.2 form length cover]
    exact observationEq.symm
  have valid := lock_allowed live successorLive sem
  have final : CpuAgrees kept next changed := by
    rw [← sem]
    change CpuAgrees kept _ (X86.step ⟨form.operation, length⟩ other)
    rw [← swapped]
    exact instruction_locality agree.2 form length live valid cover
  have otherLive : other.stopped = false := by rw [← swapped]; exact live
  have changedLive : changed.stopped = false := by
    have same := congrArg Cpu.ms final.1
    change next.ms = changed.ms at same
    change changed.ms.isSome = false
    rw [← same]
    exact successorLive
  refine ⟨changed, ?_, final⟩
  simp only [stepLoaded, otherLive, Bool.not_false, guard, if_true, Bind.bind, Option.bind,
    fetch, eventEq, enabled, show (X86.step ⟨form.operation, length⟩ other).stopped = false from changedLive]
  rfl

private theorem resume_agrees {kept : Val → Prop} {state other : Cpu}
    (external : Nat → Memory → Memory) (tick : Nat)
    (preserves : Preserves kept external) (agrees : CpuAgrees kept state other) :
    CpuAgrees kept state {other with mem := resume external tick other} := by
  refine ⟨agrees.1, fun address belongs => ?_⟩
  change state.mem.read address = (resume external tick other).read address
  rw [resume_read, preserves tick (memory other) address belongs]
  exact agrees.2 address belongs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Any scheduler preserving the borrowed bytes replays the complete
terminating serial execution with its exact trace. Internal call depth is
kept in both executions, so the replay ends at the same enclosing return. -/
theorem runUntilReturn_replay {kept : Val → Prop} {base : Val} {allowed : Access → Bool}
    (external : Nat → Memory → Memory) (preserves : Preserves kept external)
    {fuel depth tick : Nat} {state other out : Cpu} {events : List Event}
    (serial : runUntilReturn base allowed sequential fuel depth tick state = some (out, events))
    (scope : ∀ event ∈ events, AccessWithin kept event) (agrees : CpuAgrees kept state other) :
    ∃ changed, runUntilReturn base allowed (resume external) fuel depth tick other = some (changed, events) ∧
      CpuAgrees kept out changed := by
  induction fuel generalizing depth tick state other out events with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at serial
    simp only [sequential] at serial
    cases step : stepLoaded base allowed state with
    | none => rw [step] at serial; contradiction
    | some retirement =>
      obtain ⟨form, event, next⟩ := retirement
      rw [step] at serial
      simp only [Bind.bind, Option.bind] at serial
      have prepared := resume_agrees external tick preserves agrees
      by_cases finished : form = .ret ∧ depth = 0
      · rw [if_pos finished] at serial
        change some (next, [event]) = some (out, events) at serial
        simp only [Option.some.injEq, Prod.mk.injEq] at serial
        obtain ⟨rfl, rfl⟩ := serial
        obtain ⟨changed, actual, same⟩ :=
          stepLoaded_replay step prepared (scope event List.mem_cons_self)
        refine ⟨changed, ?_, same⟩
        rw [runUntilReturn.eq_2, actual]
        simp only [Bind.bind, Option.bind, finished, if_true]
        rfl
      · rw [if_neg finished] at serial
        cases tail : runUntilReturn base allowed sequential fuel (form.depthAfter depth) (tick + 1) next with
        | none => rw [tail] at serial; contradiction
        | some final =>
          obtain ⟨last, rest⟩ := final
          rw [tail] at serial
          change some (last, event :: rest) = some (out, events) at serial
          simp only [Option.some.injEq, Prod.mk.injEq] at serial
          obtain ⟨rfl, rfl⟩ := serial
          obtain ⟨resumed, actual, same⟩ :=
            stepLoaded_replay step prepared (scope event List.mem_cons_self)
          obtain ⟨changed, following, equivalent⟩ :=
            ih tail (fun e member => scope e (List.mem_cons_of_mem _ member)) same
          refine ⟨changed, ?_, equivalent⟩
          rw [runUntilReturn.eq_2, actual]
          simp only [Bind.bind, Option.bind, finished, if_false, following]
          rfl

/-- The borrowed subauthority retains every underlying permission on the
borrowed bytes. Its successful traces certify the footprint byte by byte. -/
def restrictAuthority (authority : Authority) (kept : Val → Prop) : Authority where
  executable a := authority.executable a ∧ kept a
  readable a := authority.readable a ∧ kept a
  writable a := authority.writable a ∧ kept a

private theorem permit_byte {authority : Authority} {access : Access}
    (allowed : permits authority access = true) :
    ∀ address ∈ access.addresses, match access.kind with
    | .fetch => authority.executable address
    | .read => authority.readable address
    | .write => authority.writable address := by
  classical
  unfold permits at allowed
  exact decide_eq_true_eq.mp allowed

theorem permit_restrict_scope {authority : Authority} {kept : Val → Prop} {event : Event}
    (allowed : event.accesses.all (permits (restrictAuthority authority kept)) = true) :
    AccessWithin kept event := by
  intro access member lane small
  have covered := permit_byte (List.all_eq_true.mp allowed access member) _ (by
    apply List.mem_map.mpr
    exact ⟨lane, List.mem_range.mpr small, rfl⟩)
  cases access with
  | mk kind _ _ => cases kind <;> exact covered.2

theorem permits_restrict_widen {authority : Authority} {kept : Val → Prop} {access : Access}
    (allowed : permits (restrictAuthority authority kept) access = true) :
    permits authority access = true := by
  classical
  unfold permits
  rw [decide_eq_true_eq]
  intro address member
  have lane := permit_byte allowed address member
  cases access with
  | mk kind _ _ => cases kind <;> exact lane.1

theorem stepLoaded_widen {base : Val} {source target : Access → Bool} {state next : Cpu}
    {form : Form} {event : Event} (actual : stepLoaded base source state = some (form, event, next))
    (widen : ∀ access, source access = true → target access = true) :
    stepLoaded base target state = some (form, event, next) := by
  obtain ⟨length, decoded, observed, allowed, live, finalLive, sem⟩ := stepLoaded_facts actual
  have atTarget : event.accesses.all target = true :=
    List.all_eq_true.mpr fun access mem => widen _ (List.all_eq_true.mp allowed access mem)
  simp only [stepLoaded, live, Bool.not_false, guard, if_true, Bind.bind, Option.bind,
    decoded, ← observed, atTarget, sem, finalLive]
  rfl

set_option maxRecDepth 10000 in
theorem runUntilReturn_permits {base : Val} {allowed : Access → Bool} {schedule : Schedule}
    {fuel depth tick : Nat} {state out : Cpu} {trace : List Event}
    (actual : runUntilReturn base allowed schedule fuel depth tick state = some (out, trace)) :
    ∀ event ∈ trace, event.accesses.all allowed = true := by
  induction fuel generalizing depth tick state out trace with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at actual
    let prepared := {state with mem := schedule tick state}
    cases retired : stepLoaded base allowed prepared with
    | none => rw [show stepLoaded base allowed {state with mem := schedule tick state} = none from retired] at actual; contradiction
    | some row =>
      obtain ⟨form, event, next⟩ := row
      change stepLoaded base allowed {state with mem := schedule tick state} = some (form, event, next) at retired
      rw [retired] at actual
      simp only [Bind.bind, Option.bind] at actual
      have allowedHere := (stepLoaded_facts retired).choose_spec.2.2.1
      by_cases done : form = .ret ∧ depth = 0
      · rw [if_pos done] at actual
        change some (next, [event]) = some (out, trace) at actual
        have traces : [event] = trace := congrArg Prod.snd (Option.some.inj actual)
        rw [← traces]
        intro observed member
        obtain rfl := List.mem_singleton.mp member
        exact allowedHere
      · rw [if_neg done] at actual
        cases nextRun : runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next with
        | none => rw [nextRun] at actual; contradiction
        | some result =>
          obtain ⟨last, events⟩ := result
          rw [nextRun] at actual
          change some (last, event :: events) = some (out, trace) at actual
          have traces : event :: events = trace := congrArg Prod.snd (Option.some.inj actual)
          rw [← traces]
          intro observed member
          rcases List.mem_cons.mp member with rfl | later
          · exact allowedHere
          · exact ih nextRun observed later

set_option maxRecDepth 10000 in
theorem runUntilReturn_widen {base : Val} {source target : Access → Bool} {schedule : Schedule}
    {fuel depth tick : Nat} {state out : Cpu} {trace : List Event}
    (actual : runUntilReturn base source schedule fuel depth tick state = some (out, trace))
    (widen : ∀ access, source access = true → target access = true) :
    runUntilReturn base target schedule fuel depth tick state = some (out, trace) := by
  induction fuel generalizing depth tick state out trace with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at actual ⊢
    cases retired : stepLoaded base source {state with mem := schedule tick state} with
    | none => rw [retired] at actual; contradiction
    | some row =>
      obtain ⟨form, event, next⟩ := row
      rw [retired] at actual
      rw [stepLoaded_widen retired widen]
      simp only [Bind.bind, Option.bind] at actual ⊢
      by_cases done : form = .ret ∧ depth = 0
      · simpa only [if_pos done] using actual
      · rw [if_neg done] at actual ⊢
        cases nextRun : runUntilReturn base source schedule fuel (form.depthAfter depth) (tick + 1) next with
        | none => rw [nextRun] at actual; contradiction
        | some result =>
          rw [nextRun] at actual
          rw [ih nextRun]
          exact actual

end Rlp.X86_64
