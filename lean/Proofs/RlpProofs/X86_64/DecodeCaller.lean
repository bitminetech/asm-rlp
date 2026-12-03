import RlpProofs.X86_64.DecodeEntryGrants
import RlpProofs.X86_64.DecodeReturnStatus

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

def decodeCallerRows (input : ByteArray) : List DecodeRow :=
  decodeHeaderRows ++ if input.size = 0 then [] else decodeNonemptyRows

def decodeCallerState (base : Val) (before : Cpu) (input : ByteArray) : Cpu :=
  decodeUpdates (decodePushSix base before) (decodeCallerRows input)

structure DecodeCallerFacts (place : Placement) (before : Cpu) (encoded items : Region)
    (off : Nat) (input : ByteArray) (state : Cpu) : Prop where
  mem : state.mem = (decodePushSix place.code.base before).mem
  image : ImageLoaded place.code.base state.mem
  live : state.ms = none
  direction : state.flags.df = false
  cursor : state.regs.get .rsp = before.regs.get .rsp - 48
  wire : ByteListAt state.mem.read encoded off input
  size : Sized state.mem.read items
  empty : input.size = 0 → state.rip = place.code.base + 0x26c ∧ state.regs.get .rax = 2
  nonempty : input.size ≠ 0 → state.rip = place.code.base + 0x4a ∧
    state.regs.get .rdx = encoded.base + BitVec.ofNat 64 off ∧
    state.regs.get .r9 = items.base + 24 ∧
    state.regs.get .r10 = BitVec.ofNat 64 (recordsThatFit items.bytes) ∧
    state.regs.get .r11 = 0 ∧ state.regs.get .rcx = 0 ∧
    state.regs.get .rbx = BitVec.ofNat 64 input.size ∧
    state.regs.get .rbp = -1 ∧ state.regs.get .r12 ≠ 0

theorem decode_pushed_layout
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) place authority before) :
    (.decode encoded items off input : Call).valid (decodePushSix place.code.base before).mem.read := by
  have valid := entry.2.1
  have separate := entry.2.2.1.2.2.2.2.2.1
  have awayEncoded : place.stack.Disjoint encoded :=
    separate.2 place.stack (by simp) encoded (by simp [Call.inputs])
  have awayItems : place.stack.Disjoint items :=
    (List.pairwise_cons.mp separate.1).1 items (by simp [Call.mutableRegions])
  refine ⟨valid.1.transport ?_, valid.2.transport ?_⟩
  · intro a member
    exact (decode_pushed_frame entry (fun stack => awayEncoded a ⟨stack, member⟩)).symm
  · intro a member
    exact (decode_pushed_frame entry (fun stack => awayItems a ⟨stack, member⟩)).symm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem decode_caller_prepare
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) place authority before)
    (loaded : ImageLoaded place.code.base (decodePushSix place.code.base before).mem) :
    DecodeCallerFacts place before encoded items off input (decodeCallerState place.code.base before input) ∧
      decodePrefixReady place.code.base (permits authority) (decodePushSix place.code.base before)
        (decodeCallerRows input) := by
  let pushed := decodePushSix place.code.base before
  let head := decodeHeader pushed
  let body := decodeNonempty head
  have inPc : pushed.rip = place.code.base + 0xa := rfl
  have inputLayout := decode_pushed_layout entry
  have ⟨rdi, rsi⟩ := decode_entry_args entry
  have e : pushed.regs.get .rdi = encoded.base := (decode_push_six_register _ _ (by decide)).trans rdi
  have it : pushed.regs.get .rsi = items.base := (decode_push_six_register _ _ (by decide)).trans rsi
  have cursor : pushed.regs.get .rsp = before.regs.get .rsp - 48 := decode_push_six_cursor _ _
  have entryLive : pushed.ms = none := entry.2.2.2.2.live
  have entryDF : pushed.flags.df = false := entry.2.2.2.2.df
  have ⟨wireRead, sizeRead⟩ := decode_header_grants entry
  have headReady := decode_header_ready entry inPc loaded
    (by rw [e]; exact wireRead 8 (by simp))
    (by rw [e]; exact wireRead 16 (by simp))
  have ⟨source, count, status, sp, sourceItem, mem, df, alive⟩ := decode_header_regs pushed
  have sourceWord : pushed.mem.readSize .q (encoded.base + 8) = BitVec.ofNat 64 off :=
    read_word_at inputLayout.1.1.2.2.2.2.1
  have countWord : pushed.mem.readSize .q (encoded.base + 16) = BitVec.ofNat 64 input.size :=
    read_word_at inputLayout.1.1.2.2.2.2.2
  have sizeWord : pushed.mem.readSize .q items.base = BitVec.ofNat 64 items.bytes := by
    simpa only [BitVec.add_zero] using read_word_at inputLayout.2.2.2.2
  rw [e, sourceWord] at source
  rw [e, countWord] at count
  have headPc := decode_header_pc pushed
  have countWordBits : pushed.mem.readSize .q (encoded.base + 16#64) = BitVec.ofNat 64 input.size := countWord
  rw [e, countWordBits, inPc] at headPc
  have countFit : input.size < 2 ^ 64 := inputLayout.1.1.2.2.2.2.2.1
  have emptyTest : BitVec.ofNat 64 input.size = 0#64 ↔ input.size = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFit]
    rfl
  simp only [emptyTest] at headPc
  simp only [decodeCallerState, decodeCallerRows, decodeUpdates_append]
  by_cases nil : input.size = 0
  · simp only [if_pos nil, decodeUpdates]
    change DecodeCallerFacts place before encoded items off input head ∧ _
    refine ⟨⟨mem, mem.symm ▸ loaded, alive.trans entryLive, df.trans entryDF,
      sp.trans cursor, mem.symm ▸ inputLayout.1, mem.symm ▸ inputLayout.2,
      fun _ => ⟨?_, status⟩, fun hn => (hn nil).elim⟩, decode_ready_append headReady trivial⟩
    simpa [nil, BitVec.add_assoc] using headPc
  · simp only [if_neg nil]
    change DecodeCallerFacts place before encoded items off input body ∧ _
    have nPc : head.rip = place.code.base + 0x23 := by simpa [nil, BitVec.add_assoc] using headPc
    have nReady := decode_nonempty_ready entry nPc (mem.symm ▸ loaded)
      (by rw [sourceItem, it]; exact sizeRead)
    obtain ⟨pc, table, cap, nextRow, pos, parent, root, stop, data, sp', mem', df', live'⟩ :=
      decode_nonempty_regs head
    have cap' : body.regs.get .r10 = BitVec.ofNat 64 (recordsThatFit items.bytes) := by
      change (decodeNonempty head).regs.get .r10 = _
      rw [cap, sourceItem, it, mem, sizeWord]
      exact decode_native_capacity inputLayout.2.2.2.2.1
    have joined := mem'.trans mem
    refine ⟨⟨joined, joined.symm ▸ loaded, live'.trans (alive.trans entryLive),
      df'.trans (df.trans entryDF), sp'.trans (sp.trans cursor),
      joined.symm ▸ inputLayout.1, joined.symm ▸ inputLayout.2, fun h => (nil h).elim,
      fun _ => ⟨?_, ?_, ?_, cap', nextRow, pos, stop.trans count, parent, by rw [root]; decide⟩⟩,
      decode_ready_append headReady nReady⟩
    · simpa [nPc, BitVec.add_assoc] using pc
    · simpa [BitVec.add_comm] using data.trans source
    · rw [← it, ← sourceItem]
      exact table

def decodeCallerTrace (base : Val) (before : Cpu) (input : ByteArray) : List Event :=
  decodeSaveTrace base (before.regs.get .rsp) ++
    decodeUpdateEvents (decodePushSix base before) (decodeCallerRows input)

theorem decode_caller_cert (input : ByteArray) :
    (decodeCallerRows input).all (fun row => row.checked && row.validOperands && row.scalar && row.continues) = true := by
  unfold decodeCallerRows
  split <;> decide +kernel

theorem decode_caller_prefix_run
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (entry : Entry target .decode (.decode encoded items off input) place authority before)
    (continues : let ready := decodeCallerState place.code.base before input
      DecodeCallerFacts place before encoded items off input ready →
      ∃ out trace, runUntilReturn place.code.base (permits authority) sequential
        fuel 0 (tick + 6 + (decodeCallerRows input).length) ready = some (out, trace) ∧ post out trace) :
    ∃ out trace,
      runUntilReturn place.code.base (permits authority) sequential
        (fuel + (decodeCallerRows input).length + 6) 0 tick before =
        some (out, decodeCallerTrace place.code.base before input ++ trace) ∧ post out trace := by
  let saved := decodePushSix place.code.base before
  let rows := decodeCallerRows input
  have run := decode_save_block (fuel := fuel + rows.length) (tick := tick)
    (post := fun out later => ∃ trace, later = decodeUpdateEvents saved rows ++ trace ∧ post out trace)
    entry (fun loaded => by
      obtain ⟨facts, ready⟩ := decode_caller_prepare entry loaded
      obtain ⟨out, rest, tail, value⟩ := continues facts
      exact ⟨out, _, decode_prefix_run entry (decode_caller_cert input) entry.2.2.2.2.live ready tail,
        rest, rfl, value⟩)
  obtain ⟨out, head, more, eq, actual, trace, rfl, value⟩ := run
  exact ⟨out, trace, by simpa only [decodeCallerTrace, eq, List.append_assoc, saved, rows] using actual, value⟩

end Rlp.X86_64
