import RlpProofs.X86_64.EncodeEmitByte

namespace Rlp.X86_64

open X86 Crypto.Baseline

private def singletonSource : Ea := { base := some .rsi }

def singletonSampleShape (base src : Val) : List Event :=
  [traceMark base 0x449 3 [⟨.read,src,1⟩], traceMark base 0x44c 5, traceMark base 0x451 2]

def singletonShape (base src dest : Val) (low : Bool) : List Event :=
  singletonSampleShape base src ++ if low then byteEmitShape base dest 0x453 ++ [traceMark base 0x459 5] else []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
/-- A one-byte string takes the native unprefixed path exactly for byte values
below 0x80. Above that threshold this block only reads the input and branches
to the ordinary length-prefix writer. -/
theorem encode_singleton
    {code : Region} {state : Cpu} {allowed : Access → Bool} {fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x449) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid) (fits : Rlp.X86_64.image.size ≤ code.bytes)
    (safeRegular : canonical (code.base + 0x45e) = true) (safeDone : canonical (code.base + 0x54b) = true)
    (fetch : ∀ row ∈ [(0x449, 3), (0x44c, 5), (0x451, 2), (0x453, 3), (0x456, 3), (0x459, 5)],
      allowed ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .rsi, 1⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 1⟩ = true)
    (outside : ¬ code.Contains (state.regs.get .r14))
    (continues : ∀ next steps, steps ≤ 6 →
      next.rip = (if (state.mem.read (state.regs.get .rsi)).toNat < 128 then code.base + 0x54b else code.base + 0x45e) →
      next.ms = none → ImageLoaded code.base next.mem →
      next.regs.get .r14 = (if (state.mem.read (state.regs.get .rsi)).toNat < 128 then state.regs.get .r14 + 1
        else state.regs.get .r14) →
      (∀ r, r ≠ .r14 → r ≠ .rax → next.regs.get r = state.regs.get r) →
      next.mem = (if (state.mem.read (state.regs.get .rsi)).toNat < 128 then
        state.mem.write (state.regs.get .r14) (state.mem.read (state.regs.get .rsi)) else state.mem) →
      next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + steps) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length ≤ 6 ∧
      head = (singletonShape code.base (state.regs.get .rsi) (state.regs.get .r14)
        (decide ((state.mem.read (state.regs.get .rsi)).toNat < 128))).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base allowed sequential (fuel + 6) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let byte := state.mem.read (state.regs.get .rsi)
  let loaded := linkedByteLoad code.base 0x44c .rax (state.regs.get .rsi) state
  let compared : Cpu := {loaded with
    flags := Flags.sub .d (byte.zeroExtend 64) 128 loaded.flags
    rip := code.base + 0x451}
  have value : loaded.regs.get .rax = byte.zeroExtend 64 := by
    simp [loaded, linkedByteLoad, Regs.get_set_same, byte]
  have fitsByte : byte.toNat < 256 := byte.isLt
  have eax : loaded.getReg .d .rax = byte.zeroExtend 64 := by
    rw [Cpu.getReg, value]
    apply BitVec.eq_of_toNat_eq
    simp [Value.trunc, Size.mask, Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega)]
    rw [show (4294967295 : Nat) = 2^32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show byte.toNat < 2^32 by omega)]
  have sem : X86.step ⟨.bin .cmp .d (.reg .rax) (.imm 128), 5⟩ loaded = compared := by
    rw [step_cmp_reg_imm (s := loaded) .d .rax 128 (by exact live), eax,
      show Value.trunc .d 128 = 128 by decide +kernel]
    simp [compared, loaded, linkedByteLoad, BitVec.add_assoc] <;> rfl
  have a := linked_load_byte
    (show imageDecode 0x449 = some (.zeroByte .d .rax (.mem singletonSource), 3) by decide +kernel)
    pc image live rfl (by simp [singletonSource, Ea.addr, Ea.offset]) (pc.symm ▸ fetch (0x449, 3) (by simp)) read
  have b := retire_linked_scalar
    (show imageDecode 0x44c = some (.binary .cmp .d (.reg .rax) (.imm 128), 5) by decide +kernel)
    (state := loaded) (out := compared) rfl image live live sem (measure_binary_imm ..) (fetch (0x44c, 5) (by simp))
  have cond : Cc.ae.eval compared.flags = decide (128 ≤ byte.toNat) := by
    have masked : Value.trunc .d (byte.zeroExtend 64) = byte.zeroExtend 64 := by
      simpa only [Cpu.getReg, value] using eax
    change (!decide ((Value.trunc .d (byte.zeroExtend 64)).toNat < (Value.trunc .d (128 : Val)).toNat)) = _
    rw [masked]
    have bits : (byte.zeroExtend 64).toNat = byte.toNat := by
      simp [Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega)]
    rw [bits, show (Value.trunc .d (128 : Val)).toNat = 128 by decide +kernel]
    by_cases small : byte.toNat < 128
    · simp [small, Nat.not_le.mpr small]
    · simp [small, Nat.le_of_not_gt small]
  have ptr : compared.regs.get .r14 = state.regs.get .r14 := by
    simp [compared, loaded, linkedByteLoad, Regs.get_set_ne]
  have kept (r : GPR) (notRax : r ≠ .rax) : compared.regs.get r = state.regs.get r := by
    simp [compared, loaded, linkedByteLoad, Regs.get_set_ne, notRax.symm]
  by_cases small : byte.toNat < 128
  · let ready := linkedBranchResult code.base 0x453 0x45e false compared
    have branch : Cc.ae.eval compared.flags = false := cond.trans (decide_eq_false (Nat.not_le.mpr small))
    have c := linked_branch
      (show imageDecode 0x451 = some (.branch .ae 0xb, 2) by decide +kernel)
      (state := compared) rfl image live branch (yes := 0x45e) (by decide +kernel)
      (fun _ => safeRegular) (fetch (0x451, 2) (by simp))
    let nested := fun out suffix => ∃ trace rest, trace.length = 1 ∧
      trace = [stackEvent (state.regs.get .rsp) (traceMark code.base 0x459 5)] ∧
      suffix = trace ++ rest ∧ post out rest
    obtain ⟨out, emitted, later, emittedLen, emittedShape, run, result⟩ :=
      encoder_emit_byte (post := nested) (fuel := fuel + 1) (tick := tick + 3)
        (show imageDecode 0x453 = some (.move .b (.mem encodedByteAddress) (.reg .rax), 3) by decide +kernel)
        (show imageDecode (0x453 + 3) = some (.count true .q (.reg .r14), 3) by decide +kernel)
        (state := ready) rfl live image valid fits (fetch (0x453, 3) (by simp)) (fetch (0x456, 3) (by simp))
        (ptr.symm ▸ write) (ptr.symm ▸ outside) (by
          intro beforeJump reached running codeAfter moved unchanged mem df
          have endpoint : beforeJump.rip = code.base + 0x459 := reached
          have runJump := linked_jump
            (show imageDecode 0x459 = some (.jump 0xed, 5) by decide +kernel)
            endpoint codeAfter running (yes := 0x54b) (by decide +kernel) safeDone
            (endpoint.symm ▸ fetch (0x459, 5) (by simp))
          let next := {beforeJump with rip := code.base + 0x54b}
          have taken : (state.mem.read (state.regs.get .rsi)).toNat < 128 := small
          obtain ⟨out, tail, run, fields⟩ := continues next 6 (by decide)
            (by rw [if_pos taken] <;> rfl) running codeAfter
            (by rw [if_pos taken]; exact moved.trans (congrArg (· + 1) ptr))
            (fun r x y => (unchanged r x).trans (kept r y))
            (by
              rw [if_pos taken]
              change beforeJump.mem = _
              rw [mem]
              change state.mem.write (compared.regs.get .r14) ((loaded.regs.get .rax).setWidth 8) = _
              rw [ptr, value]
              simp [byte])
            df
          refine ⟨out, observation (.jump 0xed) 5 beforeJump :: tail,
            runUntilReturn_prepend runJump (.inl (by decide)) run, [_], tail, rfl, ?_, rfl, fields⟩
          have sp : beforeJump.regs.get .rsp = state.regs.get .rsp :=
            (unchanged .rsp (by decide)).trans (kept .rsp (by decide))
          simp [observation, traceMark, stackEvent, endpoint, sp])
    obtain ⟨jump, tail, last, jumpShape, rfl, fields⟩ := result
    refine ⟨out, [observation (.zeroByte .d .rax (.mem singletonSource)) 3 state,
        observation (.binary .cmp .d (.reg .rax) (.imm 128)) 5 loaded, observation (.branch .ae 0xb) 2 compared] ++
      (emitted ++ jump), tail, ?_, ?_, ?_, fields⟩
    · simp [emittedLen, last]
    · have sp : ready.regs.get .rsp = state.regs.get .rsp := kept .rsp (by decide)
      have out : ready.regs.get .r14 = state.regs.get .r14 := ptr
      rw [sp, out] at emittedShape
      have take : (state.mem.read (state.regs.get .rsi)).toNat < 128 := small
      simp [singletonShape, singletonSampleShape, traceMark, stackEvent, observation, pc,
        singletonSource, Ea.addr, Ea.offset, loaded, compared, linkedByteLoad, Regs.get_set_ne,
        ← emittedShape, take]
      exact jumpShape
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (runUntilReturn_prepend a (.inl (by decide))
          (runUntilReturn_prepend b (.inl (by decide))
            (runUntilReturn_prepend c (.inl (by decide)) run)))
  · let next := linkedBranchResult code.base 0x453 0x45e true compared
    have branch : Cc.ae.eval compared.flags = true := cond.trans (decide_eq_true (Nat.le_of_not_gt small))
    have c := linked_branch
      (show imageDecode 0x451 = some (.branch .ae 0xb, 2) by decide +kernel)
      (state := compared) rfl image live branch (yes := 0x45e) (by decide +kernel)
      (fun _ => safeRegular) (fetch (0x451, 2) (by simp))
    have noTake : ¬ (state.mem.read (state.regs.get .rsi)).toNat < 128 := small
    obtain ⟨out, tail, run, fields⟩ := continues next 3 (by decide)
      (by rw [if_neg noTake] <;> rfl) live image (by rw [if_neg noTake]; exact ptr)
      (fun r _ y => kept r y) (by rw [if_neg noTake] <;> rfl) rfl
    have path := runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide))
        (runUntilReturn_prepend c (.inl (by decide)) run))
    exact ⟨out, [observation (.zeroByte .d .rax (.mem singletonSource)) 3 state,
      observation (.binary .cmp .d (.reg .rax) (.imm 128)) 5 loaded, observation (.branch .ae 0xb) 2 compared],
      tail, by simp only [List.length_cons, List.length_nil]; decide,
      by simp [singletonShape, singletonSampleShape, traceMark, stackEvent, observation, pc, noTake,
        singletonSource, Ea.addr, Ea.offset, loaded, compared, linkedByteLoad, Regs.get_set_ne],
      runUntilReturn_moreFuel _ _ _ path 3, fields⟩

end Rlp.X86_64
