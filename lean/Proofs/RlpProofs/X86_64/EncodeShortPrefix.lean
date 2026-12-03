import RlpProofs.X86_64.EncodeEmitByte

namespace Rlp.X86_64

open X86 Crypto.Baseline

inductive ShortPrefixRoute where
  | bytes | list

def ShortPrefixRoute.entry : ShortPrefixRoute → Nat
  | .bytes => 0x464
  | .list => 0x4e6

def ShortPrefixRoute.bias : ShortPrefixRoute → Val
  | .bytes => 0x80
  | .list => 0xbf

def ShortPrefixRoute.exit : ShortPrefixRoute → Nat
  | .bytes => 0x4a7
  | .list => 0x54b

private def ShortPrefixRoute.delta : ShortPrefixRoute → Val
  | .bytes => 0x34
  | .list => 0x56

private def ShortPrefixRoute.address (route : ShortPrefixRoute) : Ea :=
  {base := some .r9, disp := route.bias}

set_option maxRecDepth 12000 in
private theorem short_code (route : ShortPrefixRoute) :
    imageDecode route.entry = some (.address .d .rax route.address, 7) ∧
    imageDecode (route.entry + 7) = some (.move .b (.mem encodedByteAddress) (.reg .rax), 3) ∧
    imageDecode (route.entry + 10) = some (.count true .q (.reg .r14), 3) ∧
    imageDecode (route.entry + 13) = some (.jump route.delta, 2) ∧
    BitVec.ofNat 64 (route.entry + 13 + 2) + route.delta = BitVec.ofNat 64 route.exit := by
  cases route <;> decide +kernel

theorem dword_low_byte (old value : Val) :
    (Value.writeView .d old value).setWidth 8 = value.setWidth 8 := by
  simp [Value.writeView, Value.trunc, show Size.d.mask.setWidth 8 = BitVec.allOnes 8 by decide +kernel]
  rw [show 255#8 = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]

def shortPrefixShape (route : ShortPrefixRoute) (base dest : Val) : List Event :=
  traceMark base route.entry 7 ::
    byteEmitShape base dest (route.entry+7) ++ [traceMark base (route.entry+13) 2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
/-- The encoder's short byte-string and short-list branches each form and
store their actual single prefix byte, then transfer to payload or next record. -/
theorem encode_emit_short_prefix (route : ShortPrefixRoute)
    {code : Region} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + BitVec.ofNat 64 route.entry) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid) (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (safe : canonical (code.base + BitVec.ofNat 64 route.exit) = true)
    (fetch : ∀ row ∈ [(route.entry, 7), (route.entry + 7, 3), (route.entry + 10, 3), (route.entry + 13, 2)],
      allowed ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 1⟩ = true)
    (outside : ¬ code.Contains (state.regs.get .r14))
    (continues : ∀ next, next.rip = code.base + BitVec.ofNat 64 route.exit → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + 1 →
      (∀ r, r ≠ .r14 → r ≠ .rax → next.regs.get r = state.regs.get r) →
      next.mem = state.mem.write (state.regs.get .r14) ((state.regs.get .r9 + route.bias).setWidth 8) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 4) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 4 ∧
      head = (shortPrefixShape route code.base (state.regs.get .r14)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base allowed sequential (fuel + 4) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let value := state.regs.get .r9 + route.bias
  let calculated := leaReg code.base (route.entry + 7) .d .rax value state
  obtain ⟨lea, store, inc, jump, dest⟩ := short_code route
  have read : ∀ next, route.address.offset state next = value := by
    intro next
    simp [ShortPrefixRoute.address, Ea.offset, value]
  have a := linked_lea lea pc image live rfl (read _) (pc.symm ▸ fetch (route.entry, 7) (by simp))
  have pc0 : calculated.rip = code.base + BitVec.ofNat 64 (route.entry + 7) := rfl
  have aRAX : calculated.regs.get .rax = Value.writeView .d (state.regs.get .rax) value := by
    simp [calculated, leaReg, Regs.get_set_same]
  have aPtr : calculated.regs.get .r14 = state.regs.get .r14 := by
    simp [calculated, leaReg, Regs.get_set_ne]
  let nested := fun out suffix => ∃ first rest, first.length = 1 ∧
    first = [stackEvent (state.regs.get .rsp) (traceMark code.base (route.entry+13) 2)] ∧
    suffix = first ++ rest ∧ post out rest
  have three : route.entry + 7 + 3 = route.entry + 10 := by omega
  have six : route.entry + 7 + 6 = route.entry + 13 := by omega
  obtain ⟨out, row, after, rowLen, rowShape, run, data⟩ :=
    encoder_emit_byte (post := nested) (fuel := fuel + 1) (tick := tick + 1) store
      (three.symm ▸ inc) pc0 live image valid codeFits
      (fetch (route.entry + 7, 3) (by simp))
      (three.symm ▸ fetch (route.entry + 10, 3) (by simp))
      (aPtr.symm ▸ write) (aPtr.symm ▸ outside) (by
        intro beforeJump beforePC running codeLoaded bumped keep changed direction
        have loadedPC : beforeJump.rip = code.base + BitVec.ofNat 64 (route.entry + 13) := by
          rwa [six] at beforePC
        have nativeJump := linked_jump jump loadedPC codeLoaded running dest safe
          (loadedPC.symm ▸ fetch (route.entry + 13, 2) (by simp))
        let next := {beforeJump with rip := code.base + BitVec.ofNat 64 route.exit}
        have mem : next.mem = state.mem.write (state.regs.get .r14) (value.setWidth 8) := by
          change beforeJump.mem = _
          rw [changed, aPtr, aRAX, dword_low_byte]
          rfl
        obtain ⟨out, tail, run, fields⟩ := continues next rfl running
          (by exact bumped.trans (congrArg (· + 1) aPtr))
          (by
            intro r outReg acc
            exact (keep r outReg).trans (Regs.get_set_ne _ _ _ _ acc.symm))
          mem direction codeLoaded
        refine ⟨out, observation (.jump route.delta) 2 beforeJump :: tail,
          runUntilReturn_prepend nativeJump (.inl (by intro eq; cases eq)) run, [_], tail, rfl, ?_, rfl, fields⟩
        have sp : beforeJump.regs.get .rsp = state.regs.get .rsp := (keep .rsp (by decide)).trans (by simp [calculated, leaReg, Regs.get_set_ne])
        simp [observation, traceMark, stackEvent, loadedPC, sp])
  obtain ⟨jumpTrace, tail, jumpLen, jumpShape, rfl, fields⟩ := data
  refine ⟨out, observation (.address .d .rax route.address) 7 state :: row ++ jumpTrace, tail, ?_, ?_, ?_, fields⟩
  · simp [rowLen, jumpLen]
  · have stack : calculated.regs.get .rsp = state.regs.get .rsp := by simp [calculated, leaReg, Regs.get_set_ne]
    rw [aPtr, stack] at rowShape
    simp [shortPrefixShape, List.map_append, rowShape, jumpShape, observation, traceMark, stackEvent, pc]
  · simpa only [List.append_assoc, List.cons_append] using
      (runUntilReturn_prepend a (.inl (by intro eq; cases eq)) run)

end Rlp.X86_64
