import RlpProofs.ARM64.EncodeDispatch
import RlpProofs.ARM64.EncodeShortList
import RlpProofs.ARM64.EncodeLongList

namespace Rlp.ARM64
open Rlp.Reference Crypto.ARM64.Imported
open EthLib.Serialization.Rlp EthLib.Base.ByteOrder

def encodeListEmitEvents (base sp out : Addr) (payload : Nat) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x4a4#64) sp, measureEvent (base+0x4a8#64) sp] ++
    if payload < 56 then encodeShortListEvents base sp out else encodeLongListEvents base sp out payload

set_option maxRecDepth 16384 in
/-- Both real list routes dispatch from the measured total and emit only the
canonical list header. Children are emitted by subsequent record visits. -/
theorem encode_list_emit {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {payload : Nat}
    (totalFits : prefixSize payload + payload < wordLimit)
    (total : s.readReg64 .x4 = BitVec.ofNat 64 (prefixSize payload + payload))
    (pc : s.pc = base + 0x4a4#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (writable : ∀ i, i < prefixSize payload → s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 i) 1 = true)
    (owned : ∀ i, i < prefixSize payload → P (s.readReg64 .x11 + BitVec.ofNat 64 i)) :
    let header := (lengthPrefix .list payload).toOption.getD ByteArray.empty
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 110 ∧
      after.pc = base + 0x4fc#64 ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧ ByteDelta s.mem after.mem (s.readReg64 .x11) header ∧
      after.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (prefixSize payload) ∧
      CopyKeepsLoop s after ∧ (∀ a n, after.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → after.mem.canRead a n = true) ∧
      trace = encodeListEmitEvents base s.sp (s.readReg64 .x11) payload := by
  have dispatch := EncodeDispatch.longList.retire (ret := ret) pc mapped live code
  have range : (s.readReg64 .x4).toNat = prefixSize payload + payload := by
    rw [total, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show prefixSize payload + payload < 2^64 from totalFits)]
  let decideState := comparedState s 4 (.imm 56)
  have selected (target : Addr) : (decideState.setPC target).mem = s.mem ∧
      (decideState.setPC target).status = s.status ∧
      (decideState.setPC target).readReg64 .x4 = s.readReg64 .x4 ∧
      (decideState.setPC target).readReg64 .x11 = s.readReg64 .x11 := by
    have stable (q : Arm64.State) (flags : Arm64.PState) :
        ((q.setPState flags).setPC target).mem = q.mem ∧
        ((q.setPState flags).setPC target).status = q.status ∧
        ((q.setPState flags).setPC target).readReg64 .x4 = q.readReg64 .x4 ∧
        ((q.setPState flags).setPC target).readReg64 .x11 = q.readReg64 .x11 := ⟨rfl,rfl,rfl,rfl⟩
    exact stable s _
  have keepsChoice (target : Addr) : CopyKeepsLoop s (decideState.setPC target) :=
    (copy_loop_flags_kept s _).trans (copy_loop_pc_kept _ _)
  have head : ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc+4#64) s.sp]
      (decideState.setPC (if 56 < prefixSize payload + payload then base+0x4b8#64 else base+0x4ac#64)) := by
    simpa [decideState, EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold,
      UnsignedTest.test, EncodeDispatch.displacement, Arm64.Reg.x4, range, pc, BitVec.add_assoc] using dispatch
  by_cases small : payload < 56
  · have fitsShort : ¬56 < prefixSize payload + payload := Nat.not_lt_of_ge ((short_list_iff payload).mpr small)
    rw [if_neg fitsShort] at head
    let chosen := decideState.setPC (base+0x4ac#64)
    obtain ⟨mem, stateLive, keepsLen, keepsCursor⟩ := selected (base+0x4ac#64)
    have length : chosen.readReg64 .x4 = BitVec.ofNat 64 (payload+1) := by
      rw [keepsLen, total, prefixSize, if_pos small, Nat.add_comm]
    have one : 0 < prefixSize payload := by rw [prefixSize, if_pos small]; decide
    have write : chosen.mem.canWrite (chosen.readReg64 .x11) 1 = true := by
      rw [mem, keepsCursor]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using writable 0 one
    have grant : P (chosen.readReg64 .x11) := by
      rw [keepsCursor]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owned 0 one
    obtain ⟨after, body, emit, steps, done, loaded, active, cursor, effect, keeps, writePerm, readPerm, observations⟩ :=
      encode_short_list_write (ret := ret) small length rfl (mem.symm ▸ mapped)
        (stateLive.trans live) code write grant
    refine ⟨after, _, head.append emit, by simp [steps], done, active, loaded, ?_, ?_,
      (keepsChoice _).trans keeps, ?_, ?_, ?_⟩
    · rw [encode_short_list_prefix_spec small]
      simpa only [mem, keepsCursor] using effect
    · rw [cursor, keepsCursor, prefixSize, if_pos small]
    · intro a n
      rw [writePerm, mem]
    · intro a n readable
      exact readPerm a n (by rwa [mem])
    · rw [observations, keepsCursor, (keepsChoice _).stack, pc, encodeListEmitEvents, if_pos small]
      simp only [BitVec.add_assoc] <;> rfl
  · have fitsLong : 56 < prefixSize payload + payload := by
      by_contra! below
      exact small ((short_list_iff payload).mp below)
    rw [if_pos fitsLong] at head
    let chosen := decideState.setPC (base+0x4b8#64)
    obtain ⟨mem, stateLive, keepsLen, keepsCursor⟩ := selected (base+0x4b8#64)
    have wide := Nat.le_of_not_gt small
    have digitCount := prefix_long wide
    obtain ⟨after, body, emit, steps, done, active, loaded, effect, cursor, keeps, writePerm, readPerm, observations⟩ :=
      encode_long_list (ret := ret) wide totalFits (keepsLen.trans total) rfl (mem.symm ▸ mapped)
        (stateLive.trans live) code
        (fun i h => by rw [mem, keepsCursor]; exact writable i (by rwa [digitCount]))
        (fun i h => by rw [keepsCursor]; exact owned i (by rwa [digitCount]))
    refine ⟨after, _, head.append emit, ?_, done, active, loaded, ?_, ?_,
      (keepsChoice _).trans keeps, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [encode_long_prefix_spec .list wide (by unfold wordLimit at totalFits; omega)]
      simpa only [mem, keepsCursor, PayloadKind.offset] using effect
    · rw [cursor, keepsCursor, digitCount]
    · intro a n
      rw [writePerm, mem]
    · intro a n readable
      exact readPerm a n (by rwa [mem])
    · rw [observations, keepsCursor, (keepsChoice _).stack, pc, encodeListEmitEvents, if_neg small]
      simp only [BitVec.add_assoc] <;> rfl

end Rlp.ARM64
