import RlpProofs.X86_64.DecodeCaller
import RlpProofs.X86_64.DecodeFrameTrace
import RlpProofs.X86_64.DecodeFrameInit
import RlpProofs.RISCV64.DecodeAccessTrace

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

attribute [local irreducible] X86.step

def decodeHeaderTrace (base sp source : Val) : List Event :=
  [stackEvent sp (traceMark base 0xa 4 [⟨.read, source + 8, 8⟩]),
   stackEvent sp (traceMark base 0xe 3),
   stackEvent sp (traceMark base 0x11 4 [⟨.read, source + 16, 8⟩]),
   stackEvent sp (traceMark base 0x15 5),
   stackEvent sp (traceMark base 0x1a 3),
   stackEvent sp (traceMark base 0x1d 6)]

def decodeNonemptyTrace (base sp items : Val) : List Event :=
  [stackEvent sp (traceMark base 0x23 4),
   stackEvent sp (traceMark base 0x27 3 [⟨.read, items, 8⟩]),
   stackEvent sp (traceMark base 0x2a 2),
   stackEvent sp (traceMark base 0x2c 4),
   stackEvent sp (traceMark base 0x30 4),
   stackEvent sp (traceMark base 0x34 4),
   stackEvent sp (traceMark base 0x38 3),
   stackEvent sp (traceMark base 0x3b 2),
   stackEvent sp (traceMark base 0x3d 7),
   stackEvent sp (traceMark base 0x44 6)]

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem decode_header_trace {base : Val} {s : Cpu} (pc : s.rip = base + 0xa#64) :
    decodeUpdateEvents s decodeHeaderRows = decodeHeaderTrace base (s.regs.get .rsp) (s.regs.get .rdi) := by
  simp [decodeUpdateEvents, decodeHeaderRows, decodeHeaderTrace, DecodeRow.event, DecodeRow.update,
    observation, stackEvent, traceMark, pc, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset, Regs.get_set_ne,
    Regs.get_set_same, BitVec.add_assoc]

theorem decode_nonempty_trace {base : Val} {s : Cpu} (pc : s.rip = base + 0x23#64) :
    decodeUpdateEvents s decodeNonemptyRows = decodeNonemptyTrace base (s.regs.get .rsp) (s.regs.get .rsi) := by
  simp [decodeUpdateEvents, decodeNonemptyRows, decodeNonemptyTrace, DecodeRow.event, DecodeRow.update,
    observation, stackEvent, traceMark, pc, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset, Regs.get_set_ne,
    Regs.get_set_same, shiftedReg, Flags.shiftCount, BitVec.add_assoc]

theorem decodeUpdateEvents_append (s : Cpu) (rows rest : List DecodeRow) :
    decodeUpdateEvents s (rows ++ rest) =
      decodeUpdateEvents s rows ++ decodeUpdateEvents (decodeUpdates s rows) rest := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    exact congrArg (List.cons (row.event s)) (ih (row.update s))

def decodeCallerTracePublic (p : Placement) (encoded items : Region) (input : ByteArray) : List Event :=
  decodeSaveTrace p.code.base (p.stack.base + 48) ++
  decodeHeaderTrace p.code.base p.stack.base encoded.base ++
  if input.size = 0 then [] else decodeNonemptyTrace p.code.base p.stack.base items.base

theorem decode_caller_public
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) p a s) :
    decodeCallerTrace p.code.base s input = decodeCallerTracePublic p encoded items input := by
  let saved := decodePushSix p.code.base s
  let head := decodeHeader saved
  have ⟨encodedReg, itemsReg⟩ := decode_entry_args entry
  have rdi : saved.regs.get .rdi = encoded.base := (decode_push_six_register _ _ (by decide)).trans encodedReg
  have rsi : saved.regs.get .rsi = items.base := (decode_push_six_register _ _ (by decide)).trans itemsReg
  have callerSP := decode_stack_pointer entry
  have savedSP : saved.regs.get .rsp = p.stack.base := by
    rw [show saved.regs.get .rsp = s.regs.get .rsp - 48 from decode_push_six_cursor _ _, callerSP,
      BitVec.add_sub_cancel]
  have pc : saved.rip = p.code.base + 0xa := rfl
  rw [decodeCallerTrace, decodeCallerTracePublic, decodeCallerRows, decodeUpdateEvents_append,
    decode_header_trace pc, savedSP, rdi, callerSP]
  by_cases empty : input.size = 0
  · simp [empty, decodeUpdateEvents]
  · simp only [if_neg empty, List.append_assoc]
    obtain ⟨_, _, _, sp, hi, _, _⟩ := decode_header_regs saved
    have loc := decode_header_pc saved
    have valid := decode_pushed_layout entry
    have countWord : saved.mem.readSize .q (encoded.base + 16#64) = BitVec.ofNat 64 input.size :=
      read_word_at valid.1.1.2.2.2.2.2
    rw [rdi, countWord, pc] at loc
    have fit : input.size < 2 ^ 64 := valid.1.1.2.2.2.2.2.1
    have notZero : BitVec.ofNat 64 input.size ≠ 0#64 := by
      intro eq
      have num := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at num
      exact empty num
    have atHead : head.rip = p.code.base + 0x23#64 := by
      simpa only [if_neg notZero, BitVec.add_assoc] using loc
    change _ ++ (_ ++ decodeUpdateEvents head decodeNonemptyRows) = _
    have headSP : head.regs.get .rsp = p.stack.base := sp.trans savedSP
    have headItems : head.regs.get .rsi = items.base := hi.trans rsi
    rw [decode_nonempty_trace atHead, headSP, headItems]

theorem decode_header_initialized
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {a : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) p a before)
    {ptr : Val} {k : Nat} (slots : k = 8 ∨ k = 16)
    (read : ptr ∈ (Access.mk .read (encoded.base + BitVec.ofNat 64 k) 8).addresses) :
    entryReadable (.decode encoded items off input) p ptr := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp read
  have lane : j < 8 := List.mem_range.mp hj
  have bound : encoded.base.toNat + encoded.bytes ≤ 2 ^ 64 := entry.2.1.1.1.1.1
  have layout := entry.2.1.1.1
  have enough : 24 ≤ encoded.bytes := by
    have low := layout.2.1
    have endWithin := layout.2.2.2.1
    omega
  have valid : (Region.mk encoded.base 24).Valid := by change encoded.base.toNat + 24 ≤ 2 ^ 64; omega
  have fits : k + j < 24 := by rcases slots with rfl | rfl <;> omega
  left
  left
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code_address valid fits

theorem decode_items_header_initialized
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {a : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) p a before)
    {ptr : Val} (read : ptr ∈ (Access.mk .read items.base 8).addresses) :
    entryReadable (.decode encoded items off input) p ptr := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp read
  have lane : j < 8 := List.mem_range.mp hj
  have bound : items.base.toNat + items.bytes ≤ 2 ^ 64 := entry.2.1.2.1
  have enough := entry.2.1.2.2.2.1
  have valid : (Region.mk items.base 8).Valid := by change items.base.toNat + 8 ≤ 2 ^ 64; omega
  exact .inr (.inl (code_address valid lane))

theorem decode_header_trace_initialized
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {a : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) p a before)
    {previous : Val → Prop} :
    TraceInitialized (entryReadable (.decode encoded items off input) p) previous
      (decodeHeaderTrace p.code.base p.stack.base encoded.base ++
        if input.size = 0 then [] else decodeNonemptyTrace p.code.base p.stack.base items.base) := by
  apply traceInitialized_of_reads
  rw [traceReads_append]
  intro ptr belongs
  rcases List.mem_append.mp belongs with left | right
  · have reads : traceReads (decodeHeaderTrace p.code.base p.stack.base encoded.base) =
        (Access.mk .read (encoded.base + 8) 8).addresses ++
        (Access.mk .read (encoded.base + 16) 8).addresses := by
      simp [decodeHeaderTrace, traceReads, traceMark, stackEvent, Event.public]
    rw [reads] at left
    exact .inl ((List.mem_append.mp left).elim
      (decode_header_initialized (k := 8) entry (.inl rfl))
      (decode_header_initialized (k := 16) entry (.inr rfl)))
  · by_cases empty : input.size = 0
    · simp [empty, traceReads] at right
    · simp only [if_neg empty] at right
      have reads : traceReads (decodeNonemptyTrace p.code.base p.stack.base items.base) =
          (Access.mk .read items.base 8).addresses := by
        simp [decodeNonemptyTrace, traceReads, traceMark, stackEvent, Event.public]
      rw [reads] at right
      exact .inl (decode_items_header_initialized entry right)

theorem decode_caller_initialization
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {a : Authority} {s : Cpu} {body statusEvents : List Event}
    (entry : Entry target .decode (.decode encoded items off input) p a s)
    (bodyReady : TraceInitialized (Rlp.RISCV64.DecodeReadable (.decode encoded items off input))
      (fun _ => False) body)
    (statusReady : traceReads statusEvents = []) :
    TraceInitialized (entryReadable (.decode encoded items off input) p) (fun _ => False)
      (decodeCallerTracePublic p encoded items input ++ body ++ statusEvents ++
        decodeRestoreTrace p.code.base p.stack.base) := by
  have sp := decode_stack_pointer entry
  unfold decodeCallerTracePublic
  simp only [List.append_assoc]
  apply TraceInitialized.prepend (head := decodeSaveTrace p.code.base (p.stack.base + 48))
  · intro ptr seen
    change ptr ∈ ([] : List Val) at seen
    exact False.elim (List.not_mem_nil seen)
  · have rest := decode_restore_initialized entry
    rw [sp] at rest
    have tail := TraceInitialized.prepend_empty statusReady
      (rest.mono (after := fun ptr => False ∨ ptr ∈ traceWrites (decodeSaveTrace p.code.base (p.stack.base + 48)))
        (fun _ h => Or.inr h))
    have body' := bodyReady.mono_initial (other := entryReadable (.decode encoded items off input) p)
      (fun ptr => fun | .inl read => .inl read | .inr read => .inr (.inl read))
    have path := decode_initialized_append (body'.mono (fun _ h => .inl h)) tail
    have init := decode_header_trace_initialized (previous := fun ptr =>
      False ∨ ptr ∈ traceWrites (decodeSaveTrace p.code.base (p.stack.base + 48))) entry
    simpa only [List.append_assoc] using decode_initialized_append init path

end Rlp.X86_64
