import RlpProofs.RISCV64.EncodeSerialState
import RlpProofs.RISCV64.EncodeAdmissionSites
import RlpProofs.RISCV64.NestedReplay
import RlpProofs.RISCV64.NestedEffects

namespace Rlp.RISCV64

open Crypto.RISCV64 (Access Addr CPU BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Memory Preserves)
open Crypto.Keccak256 (byteLength)
open Rlp.Baseline (Placement Event)
open Rlp.Layout

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem EncodeSerial.runSailUnder {c : Call} {p : Placement} {auth : Authority} {state : State}
    (path : EncodeSerial p c state.cpu)
    (entry : Entry c p auth state) (place : p.valid c auth)
    (origin : Rlp.Baseline.function c = .encode)
    {advance : Nat → Memory → Memory} {P : Addr → Prop}
    (covers : ∀ a, p.footprint c a → P a) (keep : Preserves P advance) :
    ∃ out, target.run p auth advance c.instructionBound state = some (out, path.events) ∧
      BorrowAgreement P path.final out.cpu ∧ StateAgrees out.machine out.cpu ∧
      target.callsAndEffects .encode state path.events ∧ target.timing state path.events := by
  have loan : Preserves (p.footprint c) advance := fun tick m a here => keep tick m a (covers a here)
  have endpoint1 : p.code.Contains path.beforeMeasure.pc := by
    rw [path.reachedMeasure, ← BitVec.add_zero (Routine.measure.address p.code.base)]
    exact entry.code .measure 0 (by omega)
  have endpoint2 : p.code.Contains path.afterMeasure.pc := by
    rw [path.reachedContinuation, encodeContinuation]
    exact entry.code .encode 0x18 (Routine.offset_bound encode_admission_sites.1)
  have restoreSite : Routine.encode.opAt 0x146 = some encodeFrameExit[0].2 := by decide +kernel
  have endpoint3 : p.code.Contains path.beforeRestore.pc := by
    rw [path.reachedRestore]
    exact entry.code .encode 0x146 (Routine.offset_bound restoreSite)
  have returnSite : Routine.encode.opAt 0x152 = some measureRet := by decide +kernel
  have endpoint4 : p.code.Contains path.beforeReturn.pc := by
    rw [path.returnsAt]
    exact entry.code .encode 0x152 (Routine.offset_bound returnSite)
  have stage1 := path.startPath.prefix_readiness entry.image entry.operandGrants place
    entry.baseAligned entry.code endpoint1 path.startGrant
  have image1 := path.startPath.transfer_image entry.image stage1.allowed
  have grants1 := path.startPath.transfer_grants entry.operandGrants
  have stage2 := path.measurePath.prefix_readiness image1 grants1 place
    entry.baseAligned entry.code endpoint2 path.measureGrant
  have image2 := path.measurePath.transfer_image image1 stage2.allowed
  have grants2 := path.measurePath.transfer_grants grants1
  have stage3 := path.bodyPath.prefix_readiness image2 grants2 place
    entry.baseAligned entry.code endpoint3 path.bodyGrant
  have image3 := path.bodyPath.transfer_image image2 stage3.allowed
  have grants3 := path.bodyPath.transfer_grants grants2
  have stage4 := path.restorePath.prefix_readiness image3 grants3 place
    entry.baseAligned entry.code endpoint4 path.restoreGrant
  have image4 := path.restorePath.transfer_image image3 stage4.allowed
  have linkPath : ControlPath .encode p.code.base path.beforeReturn
      [(path.beforeReturn,measureRet)] (measureRet.step path.beforeReturn) :=
    .cons path.returnsAt returnSite (.nil _)
  have returnReady := linkPath.code_permissions image4 entry.baseAligned (entry.code .encode)
    (path.beforeReturn,measureRet) List.mem_cons_self
  have retScope : (Access.fetch path.beforeReturn.pc 2).Within P := by
    intro j inside
    exact covers _ ⟨p.code, List.mem_cons_self, returnReady.2.2 j (by change j < 2 at inside; omega)⟩
  have returned : (measureRet.step path.beforeReturn).pc = p.returnAddress := by
    rw [← path.actualReturn]
    exact path.exits
  have closing (tick : Nat) (s : CPU) (agreement : BorrowAgreement P path.beforeReturn s) :
      ∃ final, ReturnPath p advance tick s [observation measureRet path.beforeReturn] final ∧
        BorrowAgreement P path.final final := by
    rw [path.actualReturn]
    exact borrowed_last_return keep agreement path.returnsAt returnSite returnReady.1 returnReady.2.1 retScope returned
  have widen {rows : List (CPU × Op)} (ready : PrefixReadiness c p rows) :
      ∀ row ∈ rows, row.1.pc.toNat % 2 = 0 ∧
        (row.2.accesses row.1).all (Access.permitted row.1.mem) = true ∧
        (∀ a ∈ row.2.accesses row.1, a.Within P) ∧
        (Access.fetch row.1.pc 2).Within P ∧
        atCallerReturn p row.2 (row.2.step row.1) = false := by
    intro row seen
    obtain ⟨aligned, allowed, within, fetch, moves⟩ := ready.safe row seen
    exact ⟨aligned, allowed, fun a mem j fit => covers _ (within a mem j fit),
      fun j fit => covers _ (fetch j fit), moves⟩
  obtain ⟨logical, replay, copied⟩ :=
    path.startPath.borrowed_return keep (widen stage1) (tick := 0) (BorrowAgreement.refl P state.cpu)
      (fun tick s h => path.measurePath.borrowed_return keep (widen stage2) h
        (fun tick' s' h' => path.bodyPath.borrowed_return keep (widen stage3) h'
          (fun tick'' s'' h'' => path.restorePath.borrowed_return keep (widen stage4) h'' closing)))
  have safeData : ∀ e ∈ path.events, ∀ a ∈ e.reads ++ e.writes, p.footprint c a := by
    intro e observed a accessed
    simp only [EncodeSerial.events, List.mem_append, List.mem_singleton] at observed
    rcases observed with first | inner | tail | restore | rfl
    · exact stage1.footprint e first a accessed
    · exact stage2.footprint e inner a accessed
    · exact stage3.footprint e tail a accessed
    · exact stage4.footprint e restore a accessed
    · change a ∈ [] at accessed
      cases accessed
  have enough : path.events.length ≤ c.instructionBound := by
    have budget := path.work

    simp only [EncodeSerial.events, List.length_append, List.length_map, List.length_singleton]
    omega
  obtain ⟨m, executed, matchedView⟩ := replay.runSail loan entry.placement entry.image safeData entry.board entry.view enough
  have startPC : state.cpu.pc = (routine .encode).address p.code.base := by
    have h := entry.pc
    rwa [origin] at h
  have wrapperAllowed : allowedRoutine .encode .encode := Or.inl rfl
  have innerAllowed : allowedRoutine .encode .measure := Or.inr ⟨Or.inr rfl,rfl⟩
  have lastAllowed : ∀ row ∈ [(path.beforeReturn,measureRet)],
      (row.2.accesses row.1).all (Access.permitted row.1.mem) = true := by
    intro row seen
    obtain rfl := List.mem_singleton.mp seen
    change ([Access.fetch path.beforeReturn.pc 2].all (Access.permitted path.beforeReturn.mem)) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact returnReady.2.1
  refine ⟨⟨logical,m⟩, executed, copied, matchedView, ?_, ?_⟩
  · intro e observed
    simp only [EncodeSerial.events, List.mem_append, List.mem_singleton] at observed
    rcases observed with first | inner | middle | restore | rfl
    · exact path.startPath.effect_sites startPC wrapperAllowed e first
    · exact path.measurePath.effect_sites startPC innerAllowed e inner
    · exact path.bodyPath.effect_sites startPC wrapperAllowed e middle
    · exact path.restorePath.effect_sites startPC wrapperAllowed e restore
    · exact linkPath.effect_sites startPC wrapperAllowed _ List.mem_cons_self
  · intro e observed
    simp only [EncodeSerial.events, List.mem_append, List.mem_singleton] at observed
    rcases observed with first | inner | middle | restore | rfl
    · exact path.startPath.timing_from_image entry.image entry.image entry.board.decode stage1.allowed e first
    · exact path.measurePath.timing_from_image entry.image image1 entry.board.decode stage2.allowed e inner
    · exact path.bodyPath.timing_from_image entry.image image2 entry.board.decode stage3.allowed e middle
    · exact path.restorePath.timing_from_image entry.image image3 entry.board.decode stage4.allowed e restore
    · exact linkPath.timing_from_image entry.image image4 entry.board.decode lastAllowed _ List.mem_cons_self

theorem EncodeSerial.runSail {c : Call} {p : Placement} {auth : Authority} {state : State}
    (path : EncodeSerial p c state.cpu)
    (entry : Entry c p auth state) (place : p.valid c auth)
    (origin : Rlp.Baseline.function c = .encode)
    {advance : Nat → Memory → Memory} (keep : Preserves (p.footprint c) advance) :
    ∃ out, target.run p auth advance c.instructionBound state = some (out, path.events) ∧
      BorrowAgreement (p.footprint c) path.final out.cpu ∧ StateAgrees out.machine out.cpu ∧
      target.callsAndEffects .encode state path.events ∧ target.timing state path.events :=
  path.runSailUnder entry place origin (fun _ here => here) keep

#print axioms EncodeSerial.runSailUnder

end Rlp.RISCV64
