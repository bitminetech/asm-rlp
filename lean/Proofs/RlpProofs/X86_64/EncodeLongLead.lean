import RlpProofs.X86_64.EncodeHeaderDigits
import RlpProofs.X86_64.EncodeShortPrefix
import RlpProofs.X86_64.MeasureHeader

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference

def HeaderDigitRoute.lead : HeaderDigitRoute → Nat
  | .bytes => 0x47e
  | .list => 0x522

def HeaderDigitRoute.bias : HeaderDigitRoute → Val
  | .bytes => 0xb7
  | .list => 0xf7

private def leadAddress (route : HeaderDigitRoute) : Ea := { base := some .rdx, disp := route.bias }
private def scaledWidth : Ea := { index := some .rdx, scale := .s8 }

set_option maxRecDepth 12000 in
private theorem long_lead_sites (route : HeaderDigitRoute) :
    imageDecode route.lead = some (.address .d .rax (leadAddress route), 6) ∧
    imageDecode (route.lead + 6) = some (.move .b (.mem encodedByteAddress) (.reg .rax), 3) ∧
    imageDecode (route.lead + 9) = some (.count true .q (.reg .r14), 3) ∧
    imageDecode (route.lead + 12) = some (.address .q .rcx scaledWidth, 8) ∧
    route.lead + 20 = route.start := by
  cases route <;> decide +kernel

def longLeadShape (route : HeaderDigitRoute) (base dest : Val) : List Event :=
  traceMark base route.lead 6 ::
    byteEmitShape base dest (route.lead+6) ++ [traceMark base (route.lead+12) 8]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
/-- Emit the first long-form length byte and initialize the native digit
loop from the live eight-byte-scaled width. -/
theorem encode_long_lead (route : HeaderDigitRoute)
    {code : Region} {state : Cpu} {allowed : Access → Bool} {fuel tick width : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + BitVec.ofNat 64 route.lead) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid) (fits : Rlp.X86_64.image.size ≤ code.bytes)
    (widthReg : state.regs.get .rdx = BitVec.ofNat 64 width)
    (fetch : ∀ row ∈ [(route.lead, 6), (route.lead + 6, 3), (route.lead + 9, 3), (route.lead + 12, 8)],
      allowed ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 1⟩ = true)
    (outside : ¬ code.Contains (state.regs.get .r14))
    (continues : ∀ next, next.rip = code.base + BitVec.ofNat 64 route.start → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + 1 → next.regs.get .rcx = BitVec.ofNat 64 (8 * width) →
      (∀ r, r ≠ .r14 → r ≠ .rax → r ≠ .rcx → next.regs.get r = state.regs.get r) →
      next.mem = state.mem.write (state.regs.get .r14) ((BitVec.ofNat 64 width + route.bias).setWidth 8) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 4) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 4 ∧
      head = (longLeadShape route code.base (state.regs.get .r14)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base allowed sequential (fuel + 4) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let value := BitVec.ofNat 64 width + route.bias
  let made := leaReg code.base (route.lead + 6) .d .rax value state
  obtain ⟨lea, store, inc, scale, start⟩ := long_lead_sites route
  have leadOffset : ∀ ip, (leadAddress route).offset state ip = value := by
    intro ip
    simp [leadAddress, Ea.offset, value, widthReg]
  have a := linked_lea lea pc image live rfl (leadOffset _) (pc.symm ▸ fetch (route.lead, 6) (by simp))
  have madePtr : made.regs.get .r14 = state.regs.get .r14 := by
    simp [made, leaReg, Regs.get_set_ne]
  have madeWidth : made.regs.get .rdx = BitVec.ofNat 64 width := by
    simp [made, leaReg, Regs.get_set_ne, widthReg]
  have madeValue : made.regs.get .rax = Value.writeView .d (state.regs.get .rax) value := by
    simp [made, leaReg, Regs.get_set_same]
  let nested := fun out suffix => ∃ last rest, last.length = 1 ∧
    last = [stackEvent (state.regs.get .rsp) (traceMark code.base (route.lead+12) 8)] ∧
    suffix = last ++ rest ∧ post out rest
  have nine : route.lead + 6 + 3 = route.lead + 9 := by omega
  have twelve : route.lead + 6 + 6 = route.lead + 12 := by omega
  obtain ⟨out, emit, later, emitted, emitShape, run, fields⟩ :=
    encoder_emit_byte (post := nested) (fuel := fuel + 1) (tick := tick + 1)
      store (nine.symm ▸ inc) (state := made) rfl live image valid fits
      (fetch (route.lead + 6, 3) (by simp))
      (nine.symm ▸ fetch (route.lead + 9, 3) (by simp))
      (madePtr.symm ▸ write) (madePtr.symm ▸ outside) (by
        intro stored beforeScale running codeLoaded bumped keep changed direction
        have address : ∀ ip, scaledWidth.offset stored ip = BitVec.ofNat 64 (8 * width) := by
          intro ip
          simp [scaledWidth, Ea.offset, Scale.toVal, keep .rdx (by decide), madeWidth, BitVec.ofNat_mul, BitVec.mul_comm]
        have leaPC : stored.rip = code.base + BitVec.ofNat 64 (route.lead + 12) := by
          rwa [twelve] at beforeScale
        have actual := linked_lea scale leaPC codeLoaded running rfl (address _)
          (leaPC.symm ▸ fetch (route.lead + 12, 8) (by simp))
        let next := leaReg code.base (route.lead + 12 + 8) .q .rcx (BitVec.ofNat 64 (8 * width)) stored
        have pcNext : next.rip = code.base + BitVec.ofNat 64 route.start := by
          simp [next, leaReg, Nat.add_assoc, start]
        have mem : next.mem = state.mem.write (state.regs.get .r14) (value.setWidth 8) := by
          change stored.mem = _
          rw [changed, madePtr, madeValue, dword_low_byte]
          rfl
        obtain ⟨out, tail, finish, fields⟩ := continues next pcNext running
          (by simp [next, leaReg, Regs.get_set_ne, bumped, madePtr])
          (by simp [next, leaReg, Regs.get_set_same])
          (by
            intro r dst acc ctr
            have kept := (keep r dst).trans (Regs.get_set_ne _ _ _ _ acc.symm)
            simp [next, leaReg, Regs.get_set_ne, ctr.symm, kept])
          mem direction codeLoaded
        refine ⟨out, observation (.address .q .rcx scaledWidth) 8 stored :: tail,
          runUntilReturn_prepend actual (.inl (by intro bad; cases bad)) finish, [_], tail, rfl, ?_, rfl, fields⟩
        have sp : stored.regs.get .rsp = state.regs.get .rsp := (keep .rsp (by decide)).trans (by simp [made, leaReg, Regs.get_set_ne])
        simp [observation, traceMark, stackEvent, leaPC, sp])
  obtain ⟨last, tail, lastLen, lastShape, rfl, fields⟩ := fields
  refine ⟨out, observation (.address .d .rax (leadAddress route)) 6 state :: emit ++ last, tail, ?_, ?_, ?_, fields⟩
  · simp [emitted, lastLen]
  · have stack : made.regs.get .rsp = state.regs.get .rsp := by simp [made, leaReg, Regs.get_set_ne]
    rw [madePtr, stack] at emitShape
    simp [longLeadShape, List.map_append, emitShape, lastShape, observation, traceMark, stackEvent, pc]
  · simpa only [List.append_assoc, List.cons_append] using
      runUntilReturn_prepend a (.inl (by intro bad; cases bad)) run

def longBytesWidthShape (base length : Val) : List Event :=
  [traceMark base 0x473 4 [] [length], traceMark base 0x477 4, traceMark base 0x47b 3]

set_option maxRecDepth 12000 in
/-- The three instructions leading into the long-byte-string prefix compute
the same byteLength as the reference. -/
theorem encode_long_bytes_width
    {base : Val} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x473) (live : state.ms = none) (image : ImageLoaded base state.mem)
    (long : 56 ≤ (state.regs.get .r9).toNat)
    (f0 : allowed ⟨.fetch, base + 0x473, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x477, 4⟩ = true)
    (f2 : allowed ⟨.fetch, base + 0x47b, 3⟩ = true)
    (continues : ∀ next, next.rip = base + 0x47e → next.ms = none → next.mem = state.mem →
      next.regs.get .rdx = BitVec.ofNat 64 (EthLib.Base.ByteOrder.byteLength (state.regs.get .r9).toNat) →
      (∀ r, r ≠ .rdx → next.regs.get r = state.regs.get r) → next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 3) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 3 ∧
      head = (longBytesWidthShape base (state.regs.get .r9)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn base allowed sequential (fuel + 3) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let length := state.regs.get .r9
  let scanned := bitScanStep true .q .rdx length (base + 0x477) state
  let shifted := shiftedReg base 0x47b .shr .rdx 3 scanned
  let next := countState base 0x47e true .rdx shifted
  have nz : length.toNat ≠ 0 := by
    change 56 ≤ length.toNat at long
    omega
  have notZero : Value.isZero .q length = false := by
    simp only [Value.isZero, Value.trunc_q]
    apply beq_eq_false_iff_ne.mpr
    intro eq
    exact nz (congrArg BitVec.toNat eq)
  have sem : X86.step ⟨(Form.scan .q .rdx (.reg .r9)).operation, 4⟩ state = scanned := by
    simp [scanned, Form.operation, X86.step, live, Cpu.stopped, Cpu.readOperand, Cpu.getReg,
      bitcntEncodable, length, pc, BitVec.add_assoc, show (Size.q != Size.b) = true by decide]
  have rdx : scanned.regs.get .rdx = BitVec.ofNat 64 length.toNat.log2 := by
    simp [scanned, bitScanStep, notZero, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
      bitScanReverse_word length nz]
  have scanPC : scanned.rip = base + 0x477 := by simp [scanned, bitScanStep_rip]
  have scanMem : scanned.mem = state.mem := bitScanStep_mem ..
  have scanLive : scanned.ms = none := by
    simp [scanned, bitScanStep, notZero, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, live]
  have a := retire_linked_scalar
    (show imageDecode 0x473 = some (.scan .q .rdx (.reg .r9), 4) by decide +kernel) pc image live scanLive sem
    (measure_scan_accesses ..) (pc.symm ▸ f0)
  have b := linked_shift_imm
    (show imageDecode 0x477 = some (.shift .shr .q (.reg .rdx) (.imm8 3), 4) by decide +kernel)
    scanPC (scanMem.symm ▸ image) scanLive (by decide +kernel) (scanPC.symm ▸ f1)
  have c := linked_count
    (show imageDecode 0x47b = some (.count true .q (.reg .rdx), 3) by decide +kernel)
    (state := shifted) rfl (scanMem.symm ▸ image) scanLive f2
  have width : next.regs.get .rdx = BitVec.ofNat 64 (EthLib.Base.ByteOrder.byteLength length.toNat) := by
    simp [next, countState, shifted, shiftedReg, Regs.get_set_same, rdx]
    rw [EthLib.Base.ByteOrder.byteLength_of_ne_zero nz]
    apply BitVec.eq_of_toNat_eq
    have index : length.toNat.log2 < 64 := (Nat.log2_lt nz).mpr length.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show length.toNat.log2 < 2^64 by omega), BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_ofNat]
  obtain ⟨out, tail, run, fields⟩ := continues next rfl scanLive scanMem width
    (by
      intro r different
      simp [next, countState, shifted, shiftedReg, scanned, bitScanStep, notZero, Cpu.undefBit,
        Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get_set_ne, different.symm])
    (by
      simp only [next, countState, shifted, shiftedReg, if_true]
      unfold Flags.inc Flags.shiftFlags
      simp [scanned, bitScanStep, notZero, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.bitScan, Flags.fromResult])
  exact ⟨out, [observation (.scan .q .rdx (.reg .r9)) 4 state,
    observation (.shift .shr .q (.reg .rdx) (.imm8 3)) 4 scanned,
    observation (.count true .q (.reg .rdx)) 3 shifted], tail, rfl,
    by simp [longBytesWidthShape, observation, traceMark, stackEvent, pc, Cpu.readOperand, Cpu.getReg,
      scanned, bitScanStep, notZero, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
      shifted, shiftedReg, Regs.get_set_ne, length],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide)) run)), fields⟩

end Rlp.X86_64
