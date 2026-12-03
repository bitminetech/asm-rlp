import RlpProofs.ARM64.EncodeReturn
import RlpProofs.ARM64.EncodeSavedWords

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
/-- The native epilogue restores the six words spilled by the encoder
prologue whenever the body preserves those frame bytes. -/
theorem encode_restore_frame {P : Addr → Prop} {base : Addr} {entry s : Arm64.State}
    (pc : s.pc = base + 0x518#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (stack : s.sp = encodeStack entry) (aligned : s.spAligned = true)
    (readable : ∀ off ∈ [0#64, 8#64, 16#64, 24#64, 32#64, 40#64], s.mem.canRead (s.sp + off) 8 = true)
    (frame : ∀ lane, lane < 48 → P (s.sp + BitVec.ofNat 64 lane))
    (preserved : ∀ lane, lane < 48 →
      s.mem.read8 (s.sp + BitVec.ofNat 64 lane) =
        (encodeEntryState base entry).mem.read8 (s.sp + BitVec.ofNat 64 lane))
    (regs : ∀ i : BitVec 5, 18 ≤ i.toNat →
      i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 → i ≠ 22#5 → i ≠ 29#5 → i ≠ 30#5 →
      s.readReg64 (.gpr i) = entry.readReg64 (.gpr i)) :
    ∃ final trace, ProtectedPath P base (entry.readReg64 .x30) s trace final ∧ trace.length = 4 ∧
      final.pc = entry.readReg64 .x30 ∧ final.status = .Running ∧
      final.sp = entry.sp ∧ final.mem = s.mem ∧ final.vregs = s.vregs ∧
      final.readReg64 .x0 = s.readReg64 .x0 ∧ nonvolatile final = nonvolatile entry ∧ trace = encodeExitEvents base s.sp := by
  have saved := encode_saved_words entry.mem (encodeStack entry)
    (entry.readReg64 .x29) (entry.readReg64 .x30) (entry.readReg64 .x19)
    (entry.readReg64 .x20) (entry.readReg64 .x21) (entry.readReg64 .x22)
  have changeWord (off : Nat) (fits : off + 8 ≤ 48) :
      s.mem.read64 (s.sp + BitVec.ofNat 64 off) =
        (encodeEntryState base entry).mem.read64 (s.sp + BitVec.ofNat 64 off) := by
    apply encode_size_saved_word_agrees
    intro n hn
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using preserved (off+n) (by omega)
  have entryMem := (encode_entry_facts entry base).1
  have fromSaved (off : Nat) (fits : off + 8 ≤ 48) :
      s.mem.read64 (s.sp + BitVec.ofNat 64 off) =
        (encodeFrameMemory entry.mem (encodeStack entry) (entry.readReg64 .x29) (entry.readReg64 .x30)
          (entry.readReg64 .x19) (entry.readReg64 .x20) (entry.readReg64 .x21) (entry.readReg64 .x22)).read64
          (encodeStack entry+BitVec.ofNat 64 off) :=
    (changeWord off fits).trans (congrArg₂ Arm64.Memory.read64 entryMem
      (congrArg (· + BitVec.ofNat 64 off) stack))
  have w29 : s.mem.read64 s.sp = entry.readReg64 .x29 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((fromSaved 0 (by decide)).trans (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using saved.1))
  have w30 : s.mem.read64 (s.sp+8#64) = entry.readReg64 .x30 := (fromSaved 8 (by decide)).trans saved.2.1
  have w19 : s.mem.read64 (s.sp+16#64) = entry.readReg64 .x19 := (fromSaved 16 (by decide)).trans saved.2.2.1
  have w20 : s.mem.read64 (s.sp+24#64) = entry.readReg64 .x20 := (fromSaved 24 (by decide)).trans saved.2.2.2.1
  have w21 : s.mem.read64 (s.sp+32#64) = entry.readReg64 .x21 := (fromSaved 32 (by decide)).trans saved.2.2.2.2.1
  have w22 : s.mem.read64 (s.sp+40#64) = entry.readReg64 .x22 := (fromSaved 40 (by decide)).trans saved.2.2.2.2.2
  obtain ⟨final, trace, path, cost, endPC, live, sp, mem, vectors, x0, x19, x20, x21, x22, x29, x30, others, observations⟩ :=
    encode_epilogue _ _ _ _ _ _ pc loaded running code aligned readable frame w19 w20 w21 w22 w29 w30
  have returnedSP : final.sp = entry.sp := by
    rw [sp, stack, encodeStack, BitVec.add_assoc, show -48#64+48#64 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨final, trace, path, cost, endPC, live, returnedSP, mem, vectors, x0, ?_, observations⟩
  funext i
  let r := BitVec.ofNat 5 (18+i.val)
  change final.readReg64 (.gpr r) = entry.readReg64 (.gpr r)
  have num : r.toNat = 18+i.val := by
    rw [show r = BitVec.ofNat 5 (18+i.val) from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  by_cases h19 : r = 19#5
  · simpa only [h19] using x19
  by_cases h20 : r = 20#5
  · simpa only [h20] using x20
  by_cases h21 : r = 21#5
  · simpa only [h21] using x21
  by_cases h22 : r = 22#5
  · simpa only [h22] using x22
  by_cases h29 : r = 29#5
  · simpa only [h29] using x29
  by_cases h30 : r = 30#5
  · simpa only [h30] using x30
  exact (others r h19 h20 h21 h22 h29 h30).trans (regs r (by omega) h19 h20 h21 h22 h29 h30)

end Rlp.ARM64
