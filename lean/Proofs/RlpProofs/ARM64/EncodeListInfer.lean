import RlpProofs.ARM64.EncodeListAdvance
import RlpProofs.ARM64.EncodeCopyState

namespace Rlp.ARM64
open Rlp.Reference Crypto.ARM64.Imported EthLib.Base.ByteOrder

def encodeListInferEvents (base sp : Addr) (payload guess : Nat) : List Rlp.Baseline.Event :=
  encodeListCandidateEvents base sp ++
    if guess = 8 then []
    else encodeListFitEvents base sp (BitVec.ofNat 64 (prefixSize payload+payload-1-guess)) guess ++
      if guess < byteLength payload then
        [measureEvent (base+0x4d8#64) sp, measureEvent (base+0x4dc#64) sp] ++
          encodeListInferEvents base sp payload (guess+1)
      else []
termination_by byteLength payload - guess
decreasing_by omega

set_option maxRecDepth 16384 in
/-- The actual bounded search recovers both the byte width and payload
length of the canonical long-list header from the measured total. -/
theorem encode_list_infer {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {payload guess : Nat}
    (long : 56 ≤ payload) (totalFit : prefixSize payload + payload < wordLimit)
    (positive : 0 < guess) (within : guess ≤ byteLength payload)
    (total : s.readReg64 .x4 = BitVec.ofNat 64 (prefixSize payload + payload))
    (guessed : s.readReg64 .x5 = BitVec.ofNat 64 guess)
    (pc : s.pc = base + 0x4bc#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 9*(byteLength payload-guess+1) ∧
      after.pc = base + 0x4e0#64 ∧ after.mem = s.mem ∧ after.status = .Running ∧
      after.readReg64 .x5 = BitVec.ofNat 64 (byteLength payload) ∧
      after.readReg64 .x6 = BitVec.ofNat 64 payload ∧ after.readReg64 .x11 = s.readReg64 .x11 ∧
      CopyKeepsLoop s after ∧ trace = encodeListInferEvents base s.sp payload guess := by
  let length := prefixSize payload + payload
  have payloadFit : payload < wordLimit := by omega
  have limit : byteLength payload ≤ 8 := byteLength_le_of_lt (show payload < 256^8 from payloadFit)
  let one := (s.writeReg64 .x6 (s.readReg64 .x4 - 1#64)).advancePC
  let candidate := (one.writeReg64 .x6 (s.readReg64 .x4 - 1#64 - s.readReg64 .x5)).advancePC
  let next := if s.readReg64 .x5 = 8#64 then base + 0x4e0#64 else base + 0x4cc#64
  let checked := (comparedState candidate 5 (.imm 8)).setPC next
  have check := encode_list_candidate (ret := ret) pc mapped live code
  obtain ⟨checkTrace, checks, count, afterCheck, sameMem, active, gotCandidate, candidateEvents⟩ := check
  have atNext : checked.pc = next := afterCheck
  have loaded : (program base).CodeLoaded checked.mem := sameMem.symm ▸ mapped
  have running : checked.status = .Running := active
  have candidateNat : checked.readReg64 .x6 = BitVec.ofNat 64 (length - 1 - guess) := by
    change checked.readReg64 .x6 = _
    calc
      _ = s.readReg64 .x4 - 1#64 - s.readReg64 .x5 := gotCandidate
      _ = _ := by rw [total, guessed]; exact encode_list_candidate_word long payloadFit within
  have checkedTotal : checked.readReg64 .x4 = BitVec.ofNat 64 length := by
    change candidate.readReg64 .x4 = _
    simpa [candidate, one, Arm64.Reg.x4, Arm64.Reg.x6] using total
  have checkedGuess : checked.readReg64 .x5 = BitVec.ofNat 64 guess := by
    change candidate.readReg64 .x5 = _
    simpa [candidate, one, Arm64.Reg.x5, Arm64.Reg.x6] using guessed
  have cursor : checked.readReg64 .x11 = s.readReg64 .x11 := by
    change candidate.readReg64 .x11 = _
    simp [candidate, one, Arm64.Reg.x11, Arm64.Reg.x6]
  have keepsCandidate : CopyKeepsLoop s candidate := by
    have first : CopyKeepsLoop s one :=
      (copy_loop_write_kept s 6 _ (by decide)).trans (copy_loop_advance_kept _)
    have second : CopyKeepsLoop one candidate :=
      (copy_loop_write_kept one 6 _ (by decide)).trans (copy_loop_advance_kept _)
    exact first.trans second
  have keepsChecked : CopyKeepsLoop s checked :=
    (keepsCandidate.trans (copy_loop_flags_kept candidate _)).trans (copy_loop_pc_kept _ _)
  have atLimit : s.readReg64 .x5 = 8#64 ↔ guess = 8 := by
    rw [guessed, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  by_cases full : guess = 8
  · have accepted := encode_list_candidate_exact long payloadFit within (.inl (by omega))
    have pcTerminal : checked.pc = base + 0x4e0#64 := by
      rw [atNext]
      exact if_pos (atLimit.mpr full)
    refine ⟨checked, checkTrace, checks, by omega, pcTerminal, sameMem, running,
      accepted.1 ▸ checkedGuess, accepted.2 ▸ candidateNat, cursor, keepsChecked, ?_⟩
    rw [candidateEvents, encodeListInferEvents, if_pos full, List.append_nil]
  · have notFull : guess < 8 := by omega
    have atCheckFit : checked.pc = base + 0x4cc#64 := by
      rw [atNext]
      exact if_neg (fun h => full (atLimit.mp h))
    have fit := encode_list_fits (s := checked) (ret := ret) notFull checkedGuess atCheckFit
      loaded running code
    let shifted := (checked.writeReg64 .x7 (BitVec.ofNat 64 (8*guess))).advancePC
    let tested := (shifted.writeReg64 .x7 (checked.readReg64 .x6 >>> (8*guess))).advancePC
    have candidateValue : (checked.readReg64 .x6).toNat = length - 1 - guess := by
      rw [candidateNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        change length < 2^64 at totalFit
        omega)]
    have unchangedTotal (target : Addr) :
        (tested.setPC target).readReg64 .x4 = BitVec.ofNat 64 length := by
      change tested.readReg64 .x4 = _
      simpa [tested, shifted, Arm64.Reg.x4, Arm64.Reg.x7] using checkedTotal
    have unchangedGuess (target : Addr) :
        (tested.setPC target).readReg64 .x5 = BitVec.ofNat 64 guess := by
      change tested.readReg64 .x5 = _
      simpa [tested, shifted, Arm64.Reg.x5, Arm64.Reg.x7] using checkedGuess
    have unchangedCandidate (target : Addr) :
        (tested.setPC target).readReg64 .x6 = BitVec.ofNat 64 (length - 1 - guess) := by
      change tested.readReg64 .x6 = _
      simpa [tested, shifted, Arm64.Reg.x6, Arm64.Reg.x7] using candidateNat
    have unchangedCursor (target : Addr) :
        (tested.setPC target).readReg64 .x11 = s.readReg64 .x11 := by
      change tested.readReg64 .x11 = _
      simpa [tested, shifted, Arm64.Reg.x11, Arm64.Reg.x7] using cursor
    have keepsTested (target : Addr) : CopyKeepsLoop s (tested.setPC target) := by
      have stage1 : CopyKeepsLoop checked shifted :=
        (copy_loop_write_kept checked 7 _ (by decide)).trans (copy_loop_advance_kept _)
      have stage2 : CopyKeepsLoop shifted tested :=
        (copy_loop_write_kept shifted 7 _ (by decide)).trans (copy_loop_advance_kept _)
      exact ((keepsChecked.trans stage1).trans stage2).trans (copy_loop_pc_kept _ _)
    rw [candidateValue] at fit
    by_cases small : length - 1 - guess < 256^guess
    · rw [if_pos small] at fit
      have accepted := encode_list_candidate_exact long payloadFit within (.inr small)
      let finished := tested.setPC (base + 0x4e0#64)
      refine ⟨finished, _, checks.append fit, ?_, rfl, sameMem, running,
        accepted.1 ▸ unchangedGuess _, accepted.2 ▸ unchangedCandidate _, unchangedCursor _, keepsTested _, ?_⟩
      · simp only [List.length_append, count, encodeListFitEvents, List.length_cons, List.length_nil]
        omega
      · rw [candidateEvents, keepsChecked.stack, candidateNat, encodeListInferEvents, if_neg full,
          if_neg (by omega : ¬guess < byteLength payload), List.append_nil]
    · rw [if_neg small] at fit
      let rejecting := tested.setPC (base + 0x4d8#64)
      have strict : guess < byteLength payload := by
        by_contra! stop
        have same : guess = byteLength payload := by omega
        have hit := (encode_list_candidate_iff long payloadFit within).mpr same
        exact hit.elim (fun good => by omega) small
      let grown := rejecting.writeReg64 .x5 (rejecting.readReg64 .x5 + 1#64)
      let again := grown.setPC (base + 0x4bc#64)
      obtain ⟨advance, wider, stillTotal⟩ :=
        encode_list_advance (s := rejecting) (ret := ret) rfl loaded running code
      have nextGuess : again.readReg64 .x5 = BitVec.ofNat 64 (guess+1) := by
        change again.readReg64 .x5 = _
        rw [wider, unchangedGuess, BitVec.ofNat_add]
      have nextTotal : again.readReg64 .x4 = BitVec.ofNat 64 length :=
        stillTotal.trans (unchangedTotal _)
      have cursorAgain : again.readReg64 .x11 = s.readReg64 .x11 := by
        change (rejecting.writeReg64 .x5 (rejecting.readReg64 .x5 + 1#64)).readReg64 .x11 = _
        rw [show (rejecting.writeReg64 .x5 (rejecting.readReg64 .x5 + 1#64)).readReg64 .x11 =
          rejecting.readReg64 .x11 by simp [Arm64.Reg.x5, Arm64.Reg.x11]]
        exact unchangedCursor _
      have keepsAgain : CopyKeepsLoop s again :=
        ((keepsTested _).trans (copy_loop_write_kept rejecting 5 _ (by decide))).trans (copy_loop_pc_kept _ _)
      obtain ⟨finished, tail, remainder, steps, done, same, finalLive, width, rawPayload, finalCursor, finalKept, tailEvents⟩ :=
        encode_list_infer (s := again) (guess := guess+1) long totalFit (by omega) (by omega)
          nextTotal nextGuess rfl loaded running code
      refine ⟨finished, _, ((checks.append fit).append advance).append remainder, ?_,
        done, same.trans sameMem, finalLive, width, rawPayload, finalCursor.trans cursorAgain, keepsAgain.trans finalKept, ?_⟩
      · simp only [List.length_append, count, encodeListFitEvents, List.length_cons, List.length_nil]
        omega
      · have rejectPC : rejecting.pc = base+0x4d8#64 := rfl
        rw [candidateEvents, tailEvents, keepsAgain.stack, keepsChecked.stack, (keepsTested _).stack,
          candidateNat, rejectPC]
        conv_rhs => rw [encodeListInferEvents]
        rw [if_neg full, if_pos strict]
        simp only [List.append_assoc, BitVec.add_assoc] <;> rfl
termination_by byteLength payload - guess
decreasing_by omega

end Rlp.ARM64
