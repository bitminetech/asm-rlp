import RlpProofs.RISCV64.DecodePublicTrace
import RlpProofs.RISCV64.DecodeScanSites

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region Authority)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem decode_body_events {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {auth : Authority} {initial : State}
    (entry : Rlp.Baseline.Entry target .decode (.decode encoded items off input) p auth initial) :
    blockObservations (decodeBodyRows initial.cpu input items) = decodeBodyTrace p.code.base encoded items off input := by
  let s := initial.cpu
  have machine : Entry (.decode encoded items off input) p auth initial := entry.2.2.2.2
  have arg0 : s.reg 10#5 = encoded.base := machine.registers ⟨0,by change 0 < 2; decide⟩
  have arg1 : s.reg 11#5 = items.base := machine.registers ⟨1,by change 1 < 2; decide⟩
  have pc : s.pc = decodeAt p.code.base 0 := by simpa [decodeAt] using machine.pc
  by_cases empty : input.size = 0
  · simp only [decodeBodyTrace,decodeBodyRows,if_pos empty]
    exact DecodeSetupBlock.events .input pc (fun _ => arg0) (by intro h; cases h)
  · simp only [decodeBodyTrace,decodeBodyRows,if_neg empty]
    have layout : ByteListAt s.mem.read8 encoded off input := entry.2.1.1
    have arena := decode_caller_arena entry
    have size := layout.1.2.2.2.2.2
    have positive : 0 < input.size := Nat.pos_of_ne_zero empty
    have first := decode_prepare_trace pc arg0 arg1 layout.1.2.2.2.2.1 size positive arena.size.2.2.2
    let w : DecodeWorld := ⟨p.code.base,encoded.base+BitVec.ofNat 64 off,input,items,p.footprint (.decode encoded items off input),size.1⟩
    obtain ⟨_,_,beginAt,mode⟩ := decode_prepare (w:=w) pc (arg0.symm ▸ layout.1.2.2.2.2.1) (arg0.symm ▸ size)
      positive (congrArg (·+BitVec.ofNat 64 off) arg0) arg1 arena
    have rest := decode_scan_sites w _ 0 input.size (Nat.le_refl _) (Nat.zero_le _) [] #[] #[] true beginAt mode
    simp only [blockObservations,List.map_append]
    change (blockObservations _ ++ blockObservations _) = _ ++ _
    rw [first,decode_walk_sites]
    exact congrArg (List.append _) rest

theorem decode_exit_unique {input : ByteArray} {items : Region} {s : CPU} {e : DecodeExit}
    (result : DecodeNativeResult items (rlp_decode input items.bytes) s e) : e = decodeActualExit input items.bytes := by
  cases ref : rlp_decode input items.bytes with
  | ok rows =>
    rw [ref] at result
    simpa [decodeActualExit,ref] using result.1
  | error err =>
    rw [ref] at result
    change e.status = err at result
    rw [decodeActualExit,ref,←result]
    cases e <;> rfl

theorem decode_exit_events (s : CPU) (e : DecodeExit) {base : Addr} (pc : s.pc = decodeAt base e.offset) :
    blockObservations [(s,e.resultInstruction),(e.resultInstruction.step s,measureRet)] = decodeExitTrace base e := by
  simp [blockObservations,stripEvent,decodeExitTrace,bareSites,MeasureEventSite.atBase,observation,DecodeExit.resultInstruction,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,measureRet,decodeAt,pc,BitVec.ofNat_add,BitVec.add_assoc]

end Rlp.RISCV64
