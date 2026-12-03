import RlpProofs.RISCV64.DecodePublicTrace
import RlpProofs.RISCV64.DecodeControl
import RlpProofs.RISCV64.DecodeFrame
import RlpProofs.LayoutTransport
import RlpProofs.RISCV64.LinkedTraceRecover

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Authority Region Memory Preserves)
open Crypto.ARM64.Imported (read8_of_cell)
open Rlp.Baseline (Event Placement SafeTrace)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

/-- For every admissible inter-instruction schedule the real Sail machine
retires this byte-checked path and returns to the original caller. -/
theorem decode_execute {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {auth : Authority} {state : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth state)
    {advance : Nat → Memory → Memory} (keep : Preserves (p.footprint (.decode encoded items off input)) advance)
    (certificate : ∀ {s : CPU} {e : DecodeExit}, s.pc = decodeAt p.code.base e.offset → DecodeNativeResult items (rlp_decode input items.bytes) s e →
      let rows := decodeBodyRows state.cpu input items ++ [(s,e.resultInstruction),(e.resultInstruction.step s,measureRet)]
      blockObservations rows = decodePublicEvents p.code.base encoded items off input ∧
      AuthorizedRows (.decode encoded items off input) p rows ∧ ReadsAfterWrites (.decode encoded items off input) p [] (rows.map (fun row => observation row.2 row.1))) :
    ∃ out events, DecodeRun encoded items off input p auth advance state out events := by
  let c := Call.decode encoded items off input
  have machine : Entry c p auth state := entry.2.2.2.2
  have place : p.valid c auth := entry.2.2.1
  obtain ⟨s,e,body,pc,stored,value⟩ := decode_body entry
  let bodyRows := decodeBodyRows state.cpu input items
  let before := e.resultInstruction.step s
  let serial := measureRet.step before
  let preRows := bodyRows++[(s,e.resultInstruction)]
  let allRows := bodyRows++[(s,e.resultInstruction),(before,measureRet)]
  let trace := allRows.map (fun row => observation row.2 row.1)
  have pre : ControlPath .decode p.code.base state.cpu preRows before := body.append (.cons pc e.sites.1 (.nil _))
  have full : ControlPath .decode p.code.base state.cpu allRows serial := body.append (e.control s pc)
  obtain ⟨shape,allAuthorized,history⟩ := certificate pc value
  have authorized : AuthorizedRows c p preRows := by
    intro row member
    apply allAuthorized row
    change row ∈ bodyRows++[(s,e.resultInstruction),(before,measureRet)]
    have joined := List.mem_append_left ([(before,measureRet)]) member
    simpa only [preRows,List.append_assoc,List.singleton_append] using joined
  have atRet := decode_exit_before_ret e pc
  obtain ⟨status,returnPC,unchanged,_⟩ := e.effect s
  have caller : serial.pc = p.returnAddress := by
    have link : s.reg 1 = p.returnAddress :=
      (body.decode_saved (by decide : 1#5 ∈ 1#5::calleeSaved)).trans machine.link
    exact returnPC.trans ((congrArg (fun a : Addr => a &&& ~~~1#64) link).trans (decode_return_mask _ machine.linkAligned))
  have permits := machine.data_grants place pre authorized
  have budget := decode_body_bound state.cpu input items
  have enough : preRows.length+1 ≤ c.instructionBound := by
    simpa only [preRows,bodyRows,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc,c,Call.instructionBound] using budget
  obtain ⟨final,ran,related,matched⟩ := pre.runArchSail machine e.sites.2 atRet place.2.2.2.1 (out:=serial) rfl caller permits keep enough
  have actual : target.run p auth advance c.instructionBound state = some (final,trace) := by
    simpa only [trace,allRows,preRows,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using ran
  have equalReg (r : Crypto.RISCV64.Reg) : final.cpu.reg r = serial.reg r := by simp [CPU.reg,related.registers]
  have done : target.returned p state final := by
    refine ⟨?_,?_⟩
    · rw [matched.regs.pc,←related.pc,caller]
    · intro r saved
      rw [matched.regs.gprs,machine.view.regs.gprs]
      exact congrArg some ((equalReg r).trans (full.decode_saved (List.mem_cons_of_mem _ saved)))
  have resultCode : target.status final = e.status.code := by
    change ((readGpr final.machine 10#5).getD 0).toNat = _
    rw [matched.regs.gprs]
    change (final.cpu.reg 10#5).toNat = _
    refine (congrArg BitVec.toNat ((equalReg 10#5).trans status)).trans ?_
    apply Nat.mod_eq_of_lt
    cases e <;> decide
  have memory (addr : Addr) (held : p.footprint c addr) : final.cpu.mem.read8 addr = s.mem.read8 addr :=
    (read8_of_cell addr (related.memory addr held).symm).trans (congrArg (fun m : Arm64.Memory => m.read8 addr) unchanged)
  have result : c.resultAt final.cpu.mem.read8 (target.status final) := by
    rw [resultCode]
    apply Call.resultAt_transport entry.2.1 (decode_result_at value)
    intro r mem addr inside
    have held : p.footprint c addr := ⟨r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem)),inside⟩
    exact (memory addr held).symm
  have allGrants := machine.data_grants place full allAuthorized
  have permitted := full.all_grants machine (fun r h a ha d => (allGrants r h a ha d).1)
  have code := full.code_permissions machine.image machine.baseAligned (machine.code .decode)
  have safe := full.safe_observations place allAuthorized (fun row h => (code row h).2.2)
    (full.decode_stack machine entry.2.2.2.1) history
  refine ⟨final,trace,actual,done,result,?_,safe,full.decode_effects machine.pc,
    full.timing machine.image machine.board.decode permitted,full.decode_observed_sp,?_,?_,?_⟩
  · change trace.length ≤ c.instructionBound
    simpa only [trace,allRows,bodyRows,List.length_map,List.length_append,List.length_cons,List.length_nil,c,Call.instructionBound] using budget
  · simpa only [trace,List.map_map,Function.comp_def,blockObservations] using shape
  · intro addr held
    rw [memory addr held,stored]
  · intro idle
    obtain ⟨m,replayed,_⟩ := pre.runIdleSail machine e.sites.2 atRet place.2.2.2.1 (out:=serial) rfl caller permits enough
    rw [idle,replayed] at ran
    have cpu := congrArg (fun pair : State × List Event => pair.1.cpu) (Option.some.inj ran)
    exact (congrArg CPU.mem cpu.symm).trans (unchanged.trans stored)

end Rlp.RISCV64
